"""Paired translator endpoints on a frozen panel. See docs/competitors.md."""

import argparse
import ast
import contextlib
from collections import Counter
import builtins
from hashlib import sha256
import io
import json
from pathlib import Path
import re
import struct
import subprocess
import sys
from tempfile import TemporaryDirectory
import typing

from . import DEPS
from .bench import measure
from .compet_contracts import definition
from .corpus import OUT, python_call, save
from .panel import subjects
from leanfran.translate import Fn, Translator, TranslateError, py_type
from src.transpile.driver import translate_to_json

DEST = OUT / "competitors"
LIB = DEPS / "lean-leanfran/langs/Python/src/leanfran/lean/LeanPythonLib/Py.lean"
BUILTINS = {
    k: getattr(builtins, k)
    for k in (
        "int float str bool tuple set list dict len abs max min sum range enumerate zip "
        "isinstance ValueError ZeroDivisionError IndexError AssertionError TypeError"
    ).split()
}
TYPING = {
    k: getattr(typing, k)
    for k in "List Set Tuple Dict Any Optional Union Iterable Sequence".split()
}


class IsolateError(ValueError):
    """Adapter limitation, counted separately from a translator rejection."""


def isolated(src, path):
    """Bind a single undecorated declaration with reviewed annotations and literal defaults."""
    tree = ast.parse(src)
    if len(tree.body) != 1 or not isinstance(tree.body[0], ast.FunctionDef):
        raise IsolateError("multiple statements")
    f = tree.body[0]
    if f.decorator_list or f.type_params:
        raise IsolateError("decorators or generic parameters")
    args = f.args
    for x in [*args.defaults, *args.kw_defaults]:
        if x is not None:
            try:
                ast.literal_eval(x)
            except (ValueError, SyntaxError):
                raise IsolateError("nonliteral default") from None
    annotations = [a.annotation for a in ast.walk(args) if isinstance(a, ast.arg)] + [f.returns]
    for ann in annotations:
        if ann is None:
            continue
        for x in ast.walk(ann):
            if not isinstance(
                x,
                (ast.Name, ast.Load, ast.Subscript, ast.Tuple, ast.Constant, ast.BinOp, ast.BitOr),
            ):
                raise IsolateError("annotation syntax")
            if isinstance(x, ast.Constant) and x.value is not None and x.value is not Ellipsis:
                raise IsolateError("string or non-type annotation")
            if isinstance(x, ast.Name) and x.id not in TYPING and x.id not in BUILTINS:
                raise IsolateError("external annotation")
    path.write_text(src)
    env = {"__builtins__": BUILTINS, "__name__": "panel", **TYPING}
    try:
        exec(compile(tree, str(path), "exec", dont_inherit=True), env)
    except (ValueError, NameError, TypeError) as exc:
        raise IsolateError("signature binding") from exc
    return env[f.name]


def arg(value, ty):
    if ty == "bool" and type(value) is bool:
        return str(value).lower()
    if ty == "int" and type(value) is int:
        return f"({value} : Int)"
    if ty == "float" and type(value) is float:
        bits = struct.unpack(">Q", struct.pack(">d", value))[0]
        return f"(Float.ofBits {bits})"
    if ty == "str" and type(value) is str and value.isprintable():
        return json.dumps(value, ensure_ascii=False)
    if ty == ("list", "int") and type(value) is list and all(type(n) is int for n in value):
        return str(value)
    raise IsolateError("replay type")


ERR = """
def panelError : Py.Exc → String
  | .indexError => "IndexError"
  | .zeroDivisionError => "ZeroDivisionError"
  | .assertionError => "AssertionError"
  | .valueError _ => "ValueError"
  | .other n => n
  | .nonTermination => "!timeout"
"""
SHOW = {
    "int": '"i" ++ toString v',
    "bool": "toString v",
    "float": '"f" ++ toString v.toBits.toNat',
    ("list", "int"): '"[" ++ String.intercalate "," (v.map toString) ++ "]"',
}


def probes(fn, calls):
    tests = []
    expected = {}
    if fn.ret not in SHOW or not fn.positional:
        return "", expected
    types = [py_type(t, fn.fn) for _, t in fn.params]
    for i, xs in enumerate(calls):
        if len(xs) != len(types):
            continue
        try:
            values = " ".join(arg(x, t) for x, t in zip(xs, types, strict=True))
        except IsolateError:
            continue
        # Only invoke after the restricted Leanfran translator accepted the body.
        py = python_call(fn.fn, xs).split("|")[0]
        call = fn.lean_name + " " + values
        show = SHOW[fn.ret]
        expr = (
            f'match {call} with | .ok v => {show} | .error e => "error " ++ panelError e'
            if fn.fails
            else f"let v := {call}; {show}"
        )
        k = f"{fn.lean_name}.{i}"
        expected[k] = py
        tests.append(f'#eval IO.println ("@{k} " ++ ({expr}))')
    return "\n".join(tests), expected


def lean_batch(items, path, replay=False):
    """Split failed bundles. Replay errors never erase successful definition checks."""
    if not items:
        return
    src = (
        LIB.read_text()
        + ERR
        + "\n"
        + "\n".join(code + "\n" + (tests if replay else "") for _, code, tests, _ in items)
    )
    path.write_text(src)
    try:
        run = subprocess.run(["lean", str(path)], text=True, capture_output=True, timeout=90)
        out = run.stdout + run.stderr
        error = run.returncode != 0 or bool(re.search(r"declaration uses 'sorry'", out))
        msg = "Lean error" if error else None
    except subprocess.TimeoutExpired:
        msg = "timeout"
    if msg and len(items) > 1:
        mid = len(items) // 2
        lean_batch(items[:mid], path, replay)
        lean_batch(items[mid:], path, replay)
        return
    if msg:
        items[0][0]["replay" if replay else "status"] = msg
        return
    answers = dict(re.findall(r"^@(\w+\.\d+) (.*)$", out, re.M))
    for record, _, _, expected in items:
        if replay:
            differences = {
                k: [py, answers.get(k)]
                for k, py in expected.items()
                if py != answers.get(k) or "!" in py or py == "error TimeoutError"
            }
            record.update(matched=len(expected) - len(differences), differences=differences)
        else:
            record["status"] = "elaborated"
    if not replay:
        lean_batch([r for r in items if r[3]], path, True)


def backend(split):
    """Require a built PastaLean checkout. Compile the exact text returned by the API."""
    from src.api import Session
    from src.backend.lean import compile_check

    rows = []
    if not (DEPS / "PastaLean/.lake/build/bin/py2lean").is_file():
        raise RuntimeError("Build py2lean inside the pinned PastaLean checkout first.")
    with Session(target="command", mode="run", best_effort=False) as session:
        for row, _, _, fn in subjects(split):
            rec = {"id": row["id"], "project": row["project"]}
            rows.append(rec)
            try:
                response = session.translate(definition(row, fn))
                source = response.lean_code or ""
                if not response.ok:
                    rec["status"] = "translator rejection"
                elif response.degraded or re.search(
                    r"\b(admit|sorry|pyUnsupported)\b|taste[?]", source
                ):
                    rec["status"] = "incomplete output"
                elif not re.search(
                    r"\bdef\s+(?:«)?" + re.escape(fn.name) + r"(?:»)?(?:\s|\(|:)", source
                ):
                    rec["status"] = "unrecognized declaration"
                else:
                    rec["sha256"] = sha256(source.encode()).hexdigest()
                    result = compile_check(source, timeout=90)
                    rec["status"] = "elaborated" if result.ok else "Lean error"
            except Exception as exc:
                rec.update(status="tool error", diagnostic=type(exc).__name__)
    save(
        DEST / f"py2lean-{split}.json",
        dict(
            method="py2lean",
            split=split,
            rows=rows,
            total=len(rows),
            counts=dict(Counter(r["status"] for r in rows)),
        ),
    )


def translations(method, split):
    if method == "py2lean":
        return backend(split)
    with TemporaryDirectory() as td:
        rows, items = [], []
        for row, _, _, fn in subjects(split):
            ident = row["id"]
            src = definition(row, fn)
            rec = {"id": ident, "project": row["project"], "cases": len(row["calls"])}
            rows.append(rec)
            if method == "pasta":
                try:
                    with contextlib.redirect_stdout(io.StringIO()):
                        data = json.loads(translate_to_json(src, best_effort=False))
                    rec["status"] = (
                        "named IR"
                        if any(
                            n.get("node_type") == "FunctionDef" and n.get("name") == row["name"]
                            for n in data["body"]
                        )
                        else "missing definition"
                    )
                except Exception as exc:
                    rec.update(status="IR failure", diagnostic=type(exc).__name__)
                continue
            try:
                func = isolated(src, Path(td) / (ident + ".py"))
                fn = Fn(func, ident)
                code = Translator([fn]).definition(fn)
            except IsolateError as exc:
                rec.update(status="adapter rejection", diagnostic=str(exc))
            except TranslateError as exc:
                rec.update(status="translator rejection", diagnostic=exc.message[:150])
            except Exception as exc:
                rec.update(status="tool error", diagnostic=type(exc).__name__)
            else:
                tests, expected = probes(fn, row["calls"])
                rec.update(
                    status="emitted", sha256=sha256(code.encode()).hexdigest(), typed=len(expected)
                )
                items.append((rec, code, tests, expected))
        lean_batch(items, Path(td) / "Panel.lean")
        counts = dict(Counter(r["status"] for r in rows))
        metrics = {
            k: sum(r.get(k, 0) for r in rows if r["status"] == "elaborated")
            for k in ["typed", "matched"]
        }
        summary = dict(
            method=method,
            split=split,
            counts=counts,
            total=len(rows),
            cases=sum(r["cases"] for r in rows),
            **metrics,
        )
        print(summary, flush=True)
        save(DEST / f"{method}-{split}.json", dict(**summary, rows=rows))


def run(split, methods):
    for method in methods:
        args = [sys.executable, "-m", "pythonlean.competitors", split, "--worker", method]
        timing = measure(method, args)
        target = DEST / f"{method}-{split}.json"
        report = json.loads(target.read_text())
        save(target, dict(**report, **timing))


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("split", choices=["dev", "eval", "humaneval"])
    p.add_argument("--worker", choices=["pasta", "leanfran", "py2lean"], help=argparse.SUPPRESS)
    p.add_argument("--method", choices=["pasta", "leanfran", "py2lean"])
    args = p.parse_args()
    if args.worker:
        translations(args.worker, args.split)
    else:
        run(args.split, [args.method] if args.method else ["pasta", "leanfran"])
