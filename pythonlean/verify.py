"""Inventory a Python tree, try source proofs, then check the command compiler separately."""

import argparse
import ast
from hashlib import sha256
import json
from pathlib import Path
import re
import subprocess

from . import ROOT, laws, loopcert, paircert, replacecert, textcert
from .packages import Packages, HEADER
from .audit import ALLOWED
from .corpus import save
from .transfer import load_definition


def first(src, f):
    loop = next((x for x in f.body if isinstance(x, ast.For)), None)
    if loop:
        if len(loop.body) == 2 and all(isinstance(x, ast.Assign) for x in loop.body):
            yield "pair", lambda: paircert.emit(src)
        yield "fold", lambda: loopcert.HEADER + loopcert.emit(src) + "end PyLean.Text.Fold\n"
    if any(isinstance(x, ast.Attribute) and x.attr == "replace" for x in ast.walk(f)):
        yield "replace", lambda: replacecert.emit(src + "\n")
    if f.returns:
        yield "polynomial", lambda: laws.HEADER + laws.infer("subject", src) + "end PyLean.Text\n"
        yield "integer", lambda: laws.HEADER + textcert.emit("subject", src) + "end PyLean.Text\n"


def prove(path, src, timeout):
    # Put a dependency report on every named theorem in its own namespace.
    names = re.findall(r"^theorem (\w+)", src, re.M)
    if not names:
        raise ValueError("no theorem")
    if "#print axioms" not in src:
        marker = src.rindex("\nend ")
        src = src[:marker] + "\n" + "\n".join("#print axioms " + n for n in names) + src[marker:]
    path.write_text(src)
    res = subprocess.run(
        ["lake", "env", "lean", "-j1", str(path.resolve())],
        text=True,
        capture_output=True,
        timeout=timeout,
        cwd=ROOT,
    )
    out = res.stdout + res.stderr
    path.with_suffix(".log").write_text(out)
    if res.returncode or re.search(r"\b(sorryAx|sorry|native_decide|admit)\b", out):
        raise ValueError("Lean rejected candidate")
    checked = []
    for line in out.splitlines():
        m = re.fullmatch(
            r"'([^']+)' (?:does not depend on any axioms|depends on axioms: \[([^\]]+)\])", line
        )
        if not m:
            continue
        if m[2] and set(m[2].split(", ")) - ALLOWED:
            raise ValueError("unexpected axiom")
        checked.append(m[1].split(".")[-1])
    if sorted(names) != sorted(checked):
        raise ValueError("incomplete dependency audit")
    return checked


def run(root, out, timeout=120):
    files = [root] if root.is_file() else sorted(p for p in root.rglob("*.py") if p.is_file())
    if not files:
        raise ValueError("no Python files")
    rows = []
    failures = []
    out.mkdir(parents=True, exist_ok=False)
    for file in files:
        name = str(file.relative_to(root.parent if root.is_file() else root))
        try:
            data = file.read_bytes()
            raw = data.decode()
            tree = ast.parse(raw)
        except (UnicodeError, OSError, SyntaxError) as e:
            failures.append(dict(file=name, error=str(e)))
            continue
        for fn in ast.walk(tree):
            if not isinstance(fn, (ast.FunctionDef, ast.AsyncFunctionDef)):
                continue
            idx = len(rows)
            entry = dict(
                file=name,
                line=fn.lineno,
                function=fn.name,
                file_sha256=sha256(data).hexdigest(),
                exact=None,
                command=None,
                attempts=[],
            )
            rows.append(entry)
            if isinstance(fn, ast.AsyncFunctionDef):
                entry["attempts"].append(["async", "unsupported"])
                continue
            if fn in tree.body and not fn.decorator_list and "\r" not in raw:
                span = ast.get_source_segment(raw, fn)
                for route, generate in first(span, fn):
                    try:
                        text = generate()
                        if route == "replace" and not raw.splitlines(keepends=True)[
                            fn.end_lineno - 1
                        ].endswith("\n"):
                            raise ValueError("replacement grammar requires LF")
                        if (
                            route == "replace"
                            and not raw.endswith(span + "\n")
                            and span + "\n" not in raw
                        ):
                            raise ValueError("inexact source span")
                        target = out / f"item{idx}_{route}.lean"
                        goals = prove(target, text, timeout)
                    except Exception as e:
                        entry["attempts"].append([route, type(e).__name__ + ": " + str(e)[:170]])
                        continue
                    entry["exact"] = dict(route=route, path=target.name, theorems=goals)
                    break
            try:
                compiler = Packages(tree, fn)
                key = f"item{idx}"
                generated = compiler.generate(key)
                target = out / f"{key}_command.lean"
                goals = prove(target, HEADER + generated, timeout)
                entry["command"] = dict(path=target.name, theorems=goals)
                # Only the annotation and closed-call checks. No module imports or calls.
                load_definition(tree, compiler.f, compiler)
                entry["command"]["gate"] = True
            except Exception as e:
                entry["attempts"].append(["command", type(e).__name__ + ": " + str(e)[:170]])
            print(
                name,
                fn.lineno,
                fn.name,
                entry["exact"] and entry["exact"]["route"],
                bool(entry["command"]),
                flush=True,
            )
    report = dict(
        definitions=len(rows),
        files=len(files),
        unreadable=failures,
        source_checked=sum(bool(r["exact"]) for r in rows),
        command_checked=sum(bool(r["command"]) for r in rows),
        rows=rows,
    )
    save(out / "report.json", report)
    return report


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("input", type=Path)
    parser.add_argument("--out", required=True, type=Path)
    parser.add_argument("--timeout", type=int, default=120)
    args = parser.parse_args()
    report = run(args.input, args.out, args.timeout)
    print(json.dumps({k: v for k, v in report.items() if k != "rows"}))
    if (
        report["unreadable"]
        or not report["definitions"]
        or report["source_checked"] != report["definitions"]
    ):
        raise SystemExit(2)
