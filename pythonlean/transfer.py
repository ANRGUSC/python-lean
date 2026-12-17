"""Translation, axiom audit and differential replay. The original denominator stays fixed."""

import argparse
import ast
import builtins
from collections import Counter
from copy import deepcopy
from hashlib import sha256
import math
import os
import re
import signal
import subprocess
import sys

from . import ROOT
from .bench import measure
from .compiler import Compiler, Unsupported, bindings, ls, require, val
from .corpus import OUT, save, show, validate
from .extended import Extended, PREAMBLE
from .panel import subjects

DEST = OUT / "transfer"
ARCHIVE = ROOT / "artifacts/transfer"
# Pinned functions only. No module initialization, network or I/O primitives.
ALLOWED = """int str abs ord chr pow divmod enumerate all any bool float sum isinstance
tuple max min round reversed list dict len range sorted Exception RuntimeError OverflowError
KeyError IndexError ZeroDivisionError AssertionError TypeError ValueError""".split()
TYPES = {
    "int",
    "float",
    "bool",
    "str",
    "None",
    "list[int]",
    "List[int]",
    "list",
    "List",
    "dict[str,int]",
    "dict[int,int]",
    "Dict[str,int]",
    "Dict[int,int]",
}


def declared(f):
    for a in f.args.args:
        if a.annotation:
            t = ast.unparse(a.annotation).replace(" ", "").strip("'\"")
            if t not in TYPES:
                raise Unsupported("input type " + t)


def load_definition(tree, f, compiler):
    constants, imports = bindings(tree)
    env = {"__builtins__": {k: getattr(builtins, k) for k in ALLOWED}, **constants}
    for k, name in imports.items():
        if name == "sys":
            env[k] = sys
        elif name == "math":
            env[k] = math
        elif hasattr(math, name[5:]):
            env[k] = getattr(math, name[5:])
    env.update(compiler.constants)
    defs = (
        compiler.graph if isinstance(compiler, Extended) else [f, *compiler.dependencies.values()]
    )
    funcs = []
    for node in {g.name: g for g in defs}.values():
        declared(node)
        arity = {g.name: len(g.args.args) for g in defs}
        for n in ast.walk(node):
            if isinstance(n, ast.Call) and isinstance(n.func, ast.Name) and n.func.id in arity:
                require(
                    not n.keywords and len(n.args) == arity[n.func.id], "incomplete internal call"
                )
        if node.returns and ast.unparse(node.returns).replace(" ", "").startswith(
            (
                "tuple",
                "Tuple",
                "list[list",
                "List[List",
                "list[float",
                "list[str",
                "List[float",
                "List[str",
            )
        ):
            raise Unsupported("container return")
        item = deepcopy(node)
        require(not item.decorator_list, "decorator")
        # The harness supplies every argument position. Defaults are outside this execution.
        item.args.defaults = []
        item.returns = None
        for a in item.args.args:
            a.annotation = None
        funcs.append(item)
    exec(compile(ast.Module(body=funcs, type_ignores=[]), "<pinned>", "exec"), env)
    return env[f.name]


def encode(x):
    if type(x) is str:
        return "s" + str(list(map(ord, x)))
    if type(x) is dict and any(
        type(t) is not int or type(k) not in (int, str) or (type(k) is str and not k.isalnum())
        for k, t in x.items()
    ):
        return "!unsupported dict"
    return show(x)


def observe(fn, args):
    xs = deepcopy(args)

    def stop(*_):
        raise TimeoutError

    old = signal.signal(signal.SIGALRM, stop)
    try:
        signal.alarm(2)
        try:
            reply = encode(fn(*xs))
        except TimeoutError:
            reply = "!timeout"
        except (NameError, MemoryError) as ex:
            reply = "!" + type(ex).__name__
        except Exception as ex:
            reply = "error " + type(ex).__name__
        return "|".join([reply, *map(encode, xs)])
    finally:
        signal.alarm(0)
        signal.signal(signal.SIGALRM, old)


def check_batch(codes, pre, dest, keys):
    src = pre + "\n".join(codes)
    dest.write_text(src)
    env = {**os.environ, "LEAN_PATH": str(ROOT / ".lake/build/lib/lean")}
    # No direct trust in generated equations or native decisions.
    proc = subprocess.run(
        ["lean", "-j1", "-s", "65536", str(dest)],
        text=True,
        env=env,
        capture_output=True,
        timeout=480,
    )
    output = proc.stdout + proc.stderr
    dest.with_suffix(".log").write_text(output)
    if proc.returncode or re.search(r"\b(sorryAx|sorry|native_decide|admit)\b", output):
        raise RuntimeError(output[:800] + "\n" + output[-600:])
    for k in keys:
        validate(output, k)
    return dict(re.findall(r"^@(\w+\.\d+) (.*)$", output, re.M)), sha256(src.encode()).hexdigest()


def run(split, arm):
    cls = Compiler if arm == "legacy" else Extended
    tag = arm + "-" + split
    codes, rows, answers, keys, witnesses = [], [], {}, [], []
    DEST.mkdir(exist_ok=True, parents=True)
    for row, _, tree, f in subjects(split):
        key = row["id"]
        rec = {"id": key, "project": row["project"], "name": row["name"], "n": len(row["calls"])}
        rows.append(rec)
        try:
            compiler = cls(tree, f)
            src = compiler.generate(key)
            rec["emitted"] = True
            declared(f)
            fn = load_definition(tree, f, compiler)
        except Unsupported as exc:
            rec["reject"] = str(exc)
            continue
        codes.append(src)
        keys.append(key)
        rec.update(cases=[], matched=0, features=sorted(compiler.used))
        for i, args in enumerate(row["calls"]):
            probe = key + "." + str(i)
            try:
                values = ls(map(val, args))
            except Unsupported as exc:
                rec["cases"].append("input: " + str(exc))
                continue
            result = observe(fn, args)
            rec["cases"].append(probe)
            answers[probe] = (result, rec, args)
            obs = "displayE"
            codes.append(f'#eval IO.println ("@{probe} " ++ {obs} (target {key} 128 {values}))\n')
    replies, digest = check_batch(codes, PREAMBLE, DEST / (tag + ".lean"), keys)
    if replies.keys() != answers.keys():
        raise ValueError("lost or unsolicited observation")
    for p, (py, rec, args) in answers.items():
        ln = replies[p]
        rec["run"] = rec.get("run", 0) + 1
        if ln == py and "!" not in ln and "TimeoutError" not in py:
            rec["matched"] += 1
        else:
            witnesses.append(dict(probe=p, args=args, python=py, lean=ln))
    counters = Counter()
    for r in rows:
        counters.update(
            routines=1,
            calls=r["n"],
            emitted=int(bool(r.get("emitted"))),
            certified=int("reject" not in r),
            tested=int(bool(r.get("run"))),
            all_match=int(r["n"] > 0 and r.get("matched") == r["n"]),
            matched=r.get("matched", 0),
            run=r.get("run", 0),
        )
    assert counters["certified"] == len(keys)
    report = dict(
        split=split,
        arm=arm,
        metrics=counters,
        rows=rows,
        witnesses=witnesses,
        bytes_sha256=digest,
        offline_inference_tokens=0,
        edits_during_execution=0,
    )
    save(DEST / (tag + ".json"), report)
    print(tag, dict(counters), flush=True)
    return report


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("split", choices=["dev", "eval", "humaneval"])
    ap.add_argument("--arm", choices=["legacy", "extended"])
    ap.add_argument("--check", action="store_true")
    opts = ap.parse_args()
    if opts.arm:
        run(opts.split, opts.arm)
        return
    for arm in ["legacy", "extended"]:
        elapsed = measure(
            arm, [sys.executable, "-m", "pythonlean.transfer", opts.split, "--arm", arm]
        )
        tag = arm + "-" + opts.split
        save(DEST / (tag + ".time.json"), elapsed)
        if (
            opts.check
            and (DEST / (tag + ".json")).read_bytes() != (ARCHIVE / (tag + ".json")).read_bytes()
        ):
            raise SystemExit(f"changed evidence: {tag}")
        print(elapsed, flush=True)


if __name__ == "__main__":
    main()
