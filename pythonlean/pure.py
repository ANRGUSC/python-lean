"""Validate a narrow, total Python grammar before loading Leanfran functions."""

import ast
import hashlib
import importlib.util
import json
import re

from leanfran.translate import Fn, Translator
from src.transpile.driver import translate_to_json


class Unsupported(ValueError):
    pass


def require(condition, reason):
    if not condition:
        raise Unsupported(reason)


def validate(tree):
    def expression(e, names):
        match e:
            case ast.Name(id=x) if x in names:
                return
            case ast.Constant(value=n) if type(n) is int and n >= 0:
                return
            case ast.BinOp(left=l, op=ast.Add() | ast.Sub() | ast.Mult(), right=r):
                expression(l, names)
                expression(r, names)
            case _:
                raise Unsupported(f"line {e.lineno}: {ast.dump(e)}")

    def integer(t):
        return isinstance(t, ast.Name) and t.id == "int"

    require(tree.body, "empty module")
    seen = set()
    for f in tree.body:
        require(isinstance(f, ast.FunctionDef), "only top-level functions")
        args = f.args
        names = [a.arg for a in args.args]
        require(
            not (
                args.posonlyargs
                or args.vararg
                or args.kwarg
                or args.kwonlyargs
                or args.defaults
                or f.decorator_list
                or f.type_params
            ),
            "nonstandard parameters or decorators",
        )
        require(
            names and all(integer(a.annotation) for a in args.args) and integer(f.returns),
            "expected int -> int",
        )
        require(f.name not in seen and f.name != "int", "duplicate or shadowed binding")
        require(all(re.fullmatch("[a-z][a-zA-Z0-9_]*", x) for x in [*names, f.name]), "identifier")
        seen.add(f.name)
        require(
            len(f.body) == 1 and isinstance(f.body[0], ast.Return) and f.body[0].value,
            "expected one return",
        )
        expression(f.body[0].value, names)


def reflect(e, names):
    match e:
        case {"node_type": "Name", "id": arg}:
            return f"(.arg {names.index(arg)})"
        case {"node_type": "Constant", "value": n} if type(n) is int:
            return f"(.lit {n})"
        case {"node_type": "BinOp", "op": op, "left": x, "right": y} if op in {"add", "sub", "mul"}:
            return f"(.{op} {reflect(x, names)} {reflect(y, names)})"
    raise Unsupported(str(e))


def generate(path):
    source = path.read_bytes()
    validate(ast.parse(source.decode()))
    module = json.loads(translate_to_json(source.decode()))
    spec = importlib.util.spec_from_file_location("checked", path)
    env = importlib.util.module_from_spec(spec)
    exec(compile(source.decode(), str(path), "exec"), env.__dict__)
    out = [
        f"-- Generated from {path.name} (SHA256 {hashlib.sha256(source).hexdigest()})",
        "import PyLean.Core",
        "",
        "namespace PyLean.Pure",
    ]
    for ir in module["body"]:
        if ir["node_type"] == "Comment":
            continue
        name = ir["name"]
        fn = Fn(getattr(env, name), name)
        body = [n for n in ir["body"] if n["node_type"] != "Comment"]
        names = [a["arg"] for a in ir["args"]["args"]]
        expr = reflect(body[0]["value"], names)
        args = " ".join(names)
        out += [
            "",
            Translator([fn]).definition(fn),
            "",
            f"def {name}Source : Expr := {expr}",
            f"theorem {name}_preserves ({args} : Int) :",
            f"    {name}Source.eval [{', '.join(names)}] = {name} {args} := by rfl",
        ]
    return "\n".join(out + ["", "end PyLean.Pure", ""])
