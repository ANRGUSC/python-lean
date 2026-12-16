"""Execute a frozen split. No prompt calls, dynamic dependencies or source edits."""

import argparse
import ast
from collections import Counter
from copy import deepcopy
from hashlib import sha256
import json
import math
import re
import signal
import sys
import subprocess

from . import ROOT, DEPS
from .compiler import Compiler, HEADER, Unsupported, bindings, bits, ls, select, val
from .sources import LOCK

OUT = ROOT / "results"
DIGEST = "2549030bd646b6bb2c378f58946804f7f94a26934c0f84b4174f2794d41ab594"


def save(p, o):
    p.parent.mkdir(exist_ok=True, parents=True)
    p.write_text(json.dumps(o, indent=2, sort_keys=True) + "\n")


def corpus(split):
    raw = (ROOT / "benchmark/manifest.json").read_bytes()
    if sha256(raw).hexdigest() != DIGEST:
        raise ValueError("split changed")
    data = json.loads(raw)
    if data["revision"] != LOCK["TheAlgorithms/Python"]:
        raise ValueError("wrong revision")
    for r in data["routines"]:
        if r["split"] != split:
            continue
        path = DEPS / "algorithms" / r["file"]
        if sha256(path.read_bytes()).hexdigest() != r["sha256"]:
            raise ValueError(r["file"])
        m = ast.parse(path.read_bytes())
        f = select(m, r["name"])
        yield r, path, m, f


def original(path, m, f):
    # Load only the unchanged definition and the modelled global bindings.
    env, imports = bindings(m)
    for k, name in imports.items():
        env[k] = sys if name == "sys" else math if name == "math" else getattr(math, name[5:])
    env["__name__"] = "pinned"
    deps = {
        x.func.id for x in ast.walk(f) if isinstance(x, ast.Call) and isinstance(x.func, ast.Name)
    }
    helpers = [
        n for n in m.body if isinstance(n, ast.FunctionDef) and n is not f and n.name in deps
    ]
    exec(compile(ast.Module(body=[*helpers, f], type_ignores=[]), str(path), "exec"), env)
    return env[f.name]


def show(v):
    if type(v) is int:
        return "i" + str(v)
    if type(v) is bool:
        return str(v).lower()
    if type(v) is float:
        return "f" + str(bits(v))
    if v is None:
        return "none"
    if type(v) is list and all(type(i) is int for i in v):
        return json.dumps(v, separators=(",", ":"))
    if type(v) is dict:
        return (
            "{"
            + ",".join(
                sorted(
                    ("i" if type(k) is int else "s") + str(k) + "=" + str(n) for k, n in v.items()
                )
            )
            + "}"
        )
    return "!unobserved " + type(v).__name__


def python_call(fn, args):
    xs = deepcopy(args)

    def expire(*_):
        raise TimeoutError

    old = signal.signal(signal.SIGALRM, expire)
    signal.alarm(2)
    try:
        try:
            ans = show(fn(*xs))
        except Exception as exc:
            ans = "error " + type(exc).__name__
    finally:
        signal.alarm(0)
        signal.signal(signal.SIGALRM, old)
    return "|".join([ans, *map(show, xs)])


def lean(file):
    proc = subprocess.run(
        ["lake", "env", "lean", "-s", "65536", str(file)],
        text=True,
        stdout=subprocess.PIPE,
        stderr=subprocess.STDOUT,
        timeout=240,
    )
    file.with_suffix(".log").write_text(proc.stdout)
    if proc.returncode or re.search(r"sorry|admit|native_decide", proc.stdout):
        raise RuntimeError(proc.stdout[:1500])
    return proc.stdout


def evaluations(key, calls):
    return "".join(
        f'#eval IO.println ("@{key}.{j} " ++ display (target {key} 128 {ls(val(x) for x in args)}))\n'
        for j, args in enumerate(calls)
    )


def validate(out, key):
    pat = "'" + key + r"_preserves' depends on axioms: \[([^\]]+)\]"
    match = re.search(pat, out)
    if not match or set(match[1].split(", ")) - {"propext", "Quot.sound", "Classical.choice"}:
        raise ValueError("missing certificate " + key)


def evaluate(split):
    dest = OUT / split
    dest.mkdir(parents=True, exist_ok=True)
    rows = []
    expected = {}
    modules = []
    samples = []
    for r, path, m, f in corpus(split):
        k = r["id"]
        row = dict(
            id=k,
            name=r["name"],
            file=r["file"],
            cases=len(r["calls"]),
            certificate=False,
            matched=0,
        )
        rows.append(row)
        try:
            comp = Compiler(m, f)
            code = comp.generate(k)
        except Unsupported as exc:
            row.update(reason=str(exc))
            continue
        row["features"] = sorted(comp.used)
        modules.append("-- " + r["file"] + " :: " + r["name"] + "\n" + code)
        samples.append(evaluations(k, r["calls"]))
        fn = original(path, m, f)
        expected[k] = [(x, python_call(fn, x)) for x in r["calls"]]
    file = dest / "Certificates.lean"
    file.write_text(HEADER + "\n".join(modules + samples))
    out = lean(file)
    answers = dict(re.findall(r"^@(\w+\.\d+) (.*)$", out, re.M))
    witnesses = []
    for row in rows:
        k = row["id"]
        if k not in expected:
            continue
        validate(out, k)
        row["certificate"] = True
        for j, (args, py) in enumerate(expected[k]):
            actual = answers[f"{k}.{j}"]
            if py == actual and "!" not in actual and "TimeoutError" not in py:
                row["matched"] += 1
            else:
                witnesses.append(dict(id=k, args=args, python=py, lean=actual))
        row["faithful"] = row["matched"] == row["cases"]
    metrics = dict(
        split=split,
        total=len(rows),
        cases=sum(r["cases"] for r in rows),
        certified=len(expected),
        matched=sum(r["matched"] for r in rows),
        attempted=len(answers),
        all_cases=sum(bool(r.get("faithful")) for r in rows),
        rejected=dict(Counter(r["reason"] for r in rows if "reason" in r)),
        generated_sha256=sha256(file.read_bytes()).hexdigest(),
        inference_tokens=0,
        manual_edits_at_run=0,
        authoring_tokens=None,
    )
    save(dest / "report.json", dict(metrics=metrics, rows=rows, witnesses=witnesses))
    print(metrics)
    print(witnesses[:5])


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("split", choices=["dev", "heldout"])
    evaluate(parser.parse_args().split)
