"""Emit untrusted parse witnesses. Lean recomputes the parse of each source string."""

import argparse
import ast
import hashlib
import json
from pathlib import Path

from . import DEPS, ROOT

OUTPUT = ROOT / "PyLean/TextFixtures.lean"
OPS = {
    ast.Add: "plus",
    ast.Sub: "minus",
    ast.Mult: "times",
    ast.FloorDiv: "floorDiv",
    ast.Mod: "modulo",
}


def term(node):
    match node:
        case ast.Return(value=x):
            return term(x)
        case ast.Name(id=name):
            return f"(.name {json.dumps(name)})"
        case ast.Constant(value=int(value)) if type(node.value) is int:
            return f"(.number {value})"
        case ast.BinOp(left=a, op=op, right=b) if type(op) in OPS:
            return f"(.binary .{OPS[type(op)]} {term(a)} {term(b)})"
        case ast.UnaryOp(op=ast.USub(), operand=x):
            return f"(.neg {term(x)})"
        case ast.IfExp(test=t, body=y, orelse=n):
            return f"(.choose .nonzero {term(t)} {term(y)} {term(n)})"
        case ast.Raise(exc=ast.Call(func=ast.Name(id="ValueError"))):
            return ".valueError"
        case _:
            raise ValueError(f"unsupported at line {node.lineno}: {type(node).__name__}")


def suite(stmts):
    match stmts:
        case [ast.Expr(value=ast.Constant(value=str())), *body]:
            return suite(body)
        case [
            ast.If(
                test=ast.Compare(
                    left=ast.Name() as x, ops=[ast.Lt()], comparators=[ast.Constant(value=0)]
                ),
                body=[yes],
                orelse=[],
            ),
            ast.Return() as no,
        ]:
            return f"(.choose .negative {term(x)} {term(yes)} {term(no)})"
        case [ast.Return() as ret]:
            return term(ret)
        case _:
            raise ValueError("unsupported suite")


def emit(label, source):
    if not source.isascii() or any(ord(c) < 32 and c != "\n" for c in source):
        raise ValueError("expected printable ASCII and LF")
    mod = ast.parse(source)
    if len(mod.body) != 1 or not isinstance(mod.body[0], ast.FunctionDef):
        raise ValueError("expected a single function")
    node = mod.body[0]
    if node.decorator_list:
        raise ValueError("decorators")
    params = [a.arg for a in node.args.args]
    src, witness = f"{label}Src", f"{label}Def"
    return f"""-- SHA256 {hashlib.sha256(source.encode()).hexdigest()}
def {src} : String := {json.dumps(source)}
def {witness} : Definition :=
  ⟨{json.dumps(node.name)}, {json.dumps(params)}, {suite(node.body)}⟩
theorem {label}_parse : parse {src} = some {witness} := by rfl
theorem {label}_checked (args : List Int) :
    (semantics {src} args).map embed = some (executable {witness} args) :=
  accepted _ _ {label}_parse args
"""


def extract(raw, wanted):
    if "\r" in raw:
        raise ValueError("expected LF")
    for node in ast.parse(raw).body:
        if isinstance(node, ast.FunctionDef) and node.name == wanted:
            if node.decorator_list:
                raise ValueError("decorators")
            return ast.get_source_segment(raw, node)
    raise ValueError("missing definition")


def fixtures():
    raw = (ROOT / "examples/arithmetic.py").read_bytes().decode()
    for name in ("finish", "slack", "square_distance"):
        yield name, extract(raw, name)
    manifest = json.loads((ROOT / "benchmark/manifest.json").read_text())
    for row in manifest["routines"]:
        if row["id"] in {"p036", "p056"}:
            raw = (DEPS / "algorithms" / row["file"]).read_bytes()
            if hashlib.sha256(raw).hexdigest() != row["sha256"]:
                raise ValueError(row["file"])
            yield row["id"], extract(raw.decode(), row["name"])


def generate(pairs):
    header = """-- Generated with python -m pythonlean.textcert
import PyLean.TextParse

set_option maxRecDepth 16384
set_option maxHeartbeats 8000000
namespace PyLean.Text
"""
    return "\n".join([header, *(emit(*p) for p in pairs), "end PyLean.Text\n"])


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--check", action="store_true")
    parser.add_argument("path", type=Path, nargs="?")
    args = parser.parse_args()
    if args.path:
        if args.check:
            parser.error("use --check for the five committed fixtures only")
        print(generate([("input", args.path.read_bytes().decode())]), end="")
    elif args.check:
        if OUTPUT.read_text() != generate(fixtures()):
            raise SystemExit("TextFixtures.lean differs from the pinned input")
    else:
        OUTPUT.write_text(generate(fixtures()))


if __name__ == "__main__":
    main()
