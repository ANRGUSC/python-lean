"""Matched supplementary controls. Use the same mathematical postcondition in both tools."""

import argparse
import ast
from hashlib import sha256
from itertools import product
import json
import os
import re
import shutil
import signal
import subprocess
import time

from . import ROOT
from .compet_contracts import classify, run
from .corpus import OUT, save
from .laws import HEADER, infer
from .panel import subjects
from .textcert import emit, extract

# A result substitution builds the paired mutants. For each input the true
# postcondition determines exactly one integer. All four mutants change it.
SPEC = {
    "get_point_key": "z - column == row * len_board_column * len_board",
    "get_child_left_position": "z - 1 == position + position",
    "get_child_right_position": "z - 2 == position + position",
    "get_parent_position": "2 * z < position and position <= 2 * z + 2",
}
ARCHIVE = ROOT / "artifacts/paired-laws.json"
DEST = OUT / "paired-laws"
BUDGET = 30


def tasks():
    for row, _, _, f in subjects("dev"):
        if row["id"] not in {"d0461", "d0611"}:
            continue
        names = [f.name] if row["id"] == "d0461" else list(SPEC)[1:]
        for name in names:
            yield name, extract(row["source"], name)


def nagini(src, spec):
    body = src.splitlines()
    i = ast.parse(src).body[0].body[-1].lineno - 1
    expr = spec.replace("z", "Result()")
    body.insert(i, f"    Ensures({expr})")
    return "from nagini_contracts.contracts import Ensures, Result\n" + "\n".join(body) + "\n"


def lean(src, spec):
    f = ast.parse(src).body[0]
    params = [x.arg for x in f.args.args]
    names = " ".join(params)
    args = "[" + ", ".join(params) + "]"
    expr = spec.replace(" and ", " ∧ ").replace("<=", "≤").replace("==", "=")
    if f.name == "get_parent_position":
        # The only non-polynomial case uses the integer division lemma.
        proof = (
            emit("subject", src)
            + """
theorem subject_law (x : Int) :
    semantics subjectSrc [x] = some (.ok ((x-1)/2)) := by
  rw [semantics, subject_parse]
  change some (Except.ok ((x-1).fdiv 2) : Answer) = _
  rw [Int.fdiv_eq_ediv_of_nonneg _ (by decide)]
"""
        )
        tactic = "omega"
    else:
        proof = infer("subject", src)
        tactic = "grind"
    return (
        HEADER
        + proof
        + f"""
theorem contract ({names} : Int) :
    ∃ z : Int, semantics subjectSrc {args} = some (.ok z) ∧ {expr} := by
  exact ⟨_, subject_law {names}, by {tactic}⟩
#print axioms contract
end PyLean.Text
"""
    )


def validate_python(src, spec):
    # Only immutable arithmetic from the hash-pinned development files.
    f = ast.parse(src).body[0]
    ns = {"__builtins__": {}, "int": int}
    exec(src, ns)
    pred = compile(spec, "<shared postcondition>", "eval")
    names = [a.arg for a in f.args.args]
    count = 0
    for args in product(range(-2, 3), repeat=len(names)):
        z = ns[f.name](*args)
        env = dict(zip(names, args, strict=True))
        if not eval(pred, ns, dict(env, z=z)) or eval(pred, ns, dict(env, z=z + 1)):
            raise ValueError((f.name, args))
        count += 1
    return count


RSS_LIMIT_MIB = 2048


def balanced_run(command, cwd, seconds):
    """Linux affinity and a common watchdog for the entire process group."""
    import psutil

    cpus = sorted(os.sched_getaffinity(0))[:2]
    if len(cpus) != 2:
        raise RuntimeError("balanced control needs two logical CPUs")
    env = os.environ.copy()
    for key in ("JAVA_TOOL_OPTIONS", "_JAVA_OPTIONS", "JDK_JAVA_OPTIONS", "LEAN_NUM_THREADS"):
        env.pop(key, None)
    start = time.monotonic()
    peak = 0
    logfile = cwd / "process.log"
    flag = None
    with (
        logfile.open("wb") as stream,
        subprocess.Popen(
            ["taskset", "-c", ",".join(map(str, cpus)), *command],
            cwd=cwd,
            stdout=stream,
            stderr=subprocess.STDOUT,
            env=env,
            start_new_session=True,
        ) as child,
    ):
        root = psutil.Process(child.pid)
        try:
            while (rc := child.poll()) is None:
                try:
                    processes = [root, *root.children(recursive=True)]
                    rss = 0
                    for p in processes:
                        try:
                            rss += p.memory_info().rss
                        except psutil.NoSuchProcess:
                            pass
                    peak = max(peak, rss)
                except psutil.NoSuchProcess:
                    pass
                if peak > RSS_LIMIT_MIB * 2**20:
                    flag = "memory limit"
                    break
                if time.monotonic() - start >= seconds:
                    flag = "timeout"
                    break
                time.sleep(0.01)
        finally:
            if child.poll() is None:
                try:
                    os.killpg(child.pid, signal.SIGKILL)
                except ProcessLookupError:
                    pass
    metrics = dict(seconds=round(time.monotonic() - start, 3), peak_rss_mib=round(peak / 2**20, 1))
    if flag:
        metrics["limit"] = flag
    return rc, logfile.read_text(errors="replace"), metrics


def compare(balanced=False):
    runner = balanced_run if balanced else run
    DEST.mkdir(exist_ok=True, parents=True)
    os.environ["LEAN_PATH"] = str(ROOT / ".lake/build/lib/lean")
    outcomes = []
    for name, src in tasks():
        ok = validate_python(src, SPEC[name])
        for mutant in (False, True):
            spec = SPEC[name].replace("z", "(z + 1)") if mutant else SPEC[name]
            for method, gen in (("lean", lean), ("nagini", nagini)):
                t = time.monotonic()
                code = gen(src, spec)
                generation = time.monotonic() - t
                cwd = DEST / (name + ("_mutant" if mutant else "_valid")) / method
                cwd.mkdir(exist_ok=True, parents=True)
                file = cwd / ("Matched.lean" if method == "lean" else "matched.py")
                file.write_text(code)
                rc, out, metrics = runner([shutil.which(method), str(file.resolve())], cwd, BUDGET)
                if "limit" in metrics:
                    status = metrics["limit"]
                elif method == "nagini":
                    status = classify(method, rc, out)
                elif rc is None:
                    status = "timeout"
                elif (
                    rc == 0
                    and "'PyLean.Text.contract'" in out
                    and not re.search(r"\b(sorryAx|sorry|admit|native_decide)\b", out)
                ):
                    status = "verified"
                elif rc != 0 and ("grind" in out or "omega" in out) and "maximum" not in out:
                    status = "unproved"
                else:
                    status = "tool error"
                row = dict(
                    name=name,
                    method=method,
                    mutant=mutant,
                    spec=spec,
                    source=sha256(src.encode()).hexdigest(),
                    input=sha256(code.encode()).hexdigest(),
                    generation_seconds=round(generation, 6),
                    observations=ok,
                    status=status,
                    **metrics,
                )
                outcomes.append(row)
                print(name, mutant, method, status, metrics, flush=True)
    if len(outcomes) != 16:
        raise ValueError("incomplete results")
    data = dict(budget_seconds=BUDGET, runs=outcomes)
    if balanced:
        data.update(cpu_count=2, sampled_rss_limit_mib=RSS_LIMIT_MIB)
    save(DEST / ("balanced.json" if balanced else "matched.json"), data)
    return data


def verdicts(data):
    return [
        {k: v for k, v in r.items() if k not in {"generation_seconds", "seconds", "peak_rss_mib"}}
        for r in data["runs"]
    ]


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--check", action="store_true")
    p.add_argument("--balanced", action="store_true")
    args = p.parse_args()
    report = compare(args.balanced)
    if any(r["mutant"] and r["status"] == "verified" for r in report["runs"]):
        raise SystemExit("accepted a known false contract")
    if args.check and verdicts(report) != verdicts(json.loads(ARCHIVE.read_text())):
        raise SystemExit("matched control drift")
