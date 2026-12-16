"""Closed-world AST elaboration to PyLean.Py. Does not execute the input."""

import ast
import json
import math
import struct
import re
from pathlib import Path

from .pure import require, Unsupported


def bits(x):
    return struct.unpack(">Q", struct.pack(">d", x))[0]


def q(x):
    require(isinstance(x, str) and x.isprintable(), "non-printable string")
    return json.dumps(x, ensure_ascii=False)


def ls(items):
    return "[" + ", ".join(items) + "]"


def val(v):
    if type(v) is bool:
        return ".b " + str(v).lower()
    if type(v) is int:
        return f".i ({v})"
    if type(v) is float:
        return f".f (Float.ofBits {bits(v)})"
    if type(v) is str:
        return ".str " + q(v)
    if v is None:
        return ".nil"
    if type(v) is list and all(type(x) is int for x in v):
        return ".vec " + ls(map(str, v))
    if type(v) is dict:
        pairs = []
        for k, x in v.items():
            require(type(x) is int and type(k) in (str, int), "dictionary domain")
            pairs.append("(" + q(("s" if type(k) is str else "i") + str(k)) + "," + str(x) + ")")
        return ".fields false " + ls(pairs)
    raise Unsupported("constant " + type(v).__name__)


def literal(x):
    return "(lit (" + val(x) + "))"


def bindings(m):
    constants, imports = {}, {}
    for n in m.body:
        if isinstance(n, ast.ImportFrom) and n.module == "math" and n.level == 0:
            for a in n.names:
                imports[a.asname or a.name] = "math." + a.name
        if isinstance(n, ast.Import):
            for a in n.names:
                if a.name in ("math", "sys"):
                    imports[a.asname or a.name] = a.name
        if isinstance(n, ast.Assign) and len(n.targets) == 1 and isinstance(n.targets[0], ast.Name):
            try:
                v = ast.literal_eval(n.value)
                if type(v) in (float, int, bool):
                    constants[n.targets[0].id] = v
            except (TypeError, ValueError):
                pass
    return constants, imports


OPS = "Add Sub Mult FloorDiv Div Mod Pow LShift RShift BitAnd BitXor BitOr Lt Gt GtE LtE Eq NotEq In NotIn".split()
CALLS = "len abs int float bool range list min max sorted sum all any pow math.pow math.sqrt math.sin math.cos math.radians math.degrees math.nextafter".split()
ERRORS = "TypeError ValueError IndexError KeyError AssertionError ZeroDivisionError Exception RuntimeError OverflowError".split()


class Compiler:
    def __init__(self, m, f, limit=1024):
        self.f = f
        self.params = [a.arg for a in f.args.args]
        self.names = set(self.params) | {
            n.id for n in ast.walk(f) if isinstance(n, ast.Name) and isinstance(n.ctx, ast.Store)
        }
        self.constants, self.imports = bindings(m)
        self.limit = limit
        self.used = set()
        self.m = m
        self.dependencies = {}
        self.helpers = {x.name: x for x in m.body if isinstance(x, ast.FunctionDef) and x is not f}
        a = f.args
        require(
            not (
                f.decorator_list
                or a.vararg
                or a.kwarg
                or a.posonlyargs
                or a.kwonlyargs
                or f.type_params
            ),
            "signature or decorator",
        )
        require(
            not any(
                isinstance(
                    n,
                    (
                        ast.Global,
                        ast.Nonlocal,
                        ast.Lambda,
                        ast.NamedExpr,
                        ast.FunctionDef,
                        ast.AsyncFunctionDef,
                        ast.ClassDef,
                    ),
                )
                and n is not f
                for n in ast.walk(f)
            ),
            "nested scope or assignment expression",
        )

    def symbol(self, n):
        if isinstance(n, ast.Name):
            if n.id in self.names:
                return None
            return self.imports.get(n.id, n.id)
        if (
            isinstance(n, ast.Attribute)
            and self.symbol(n.value) == "math"
            and isinstance(n.value, ast.Name)
            and n.value.id in self.imports
        ):
            return "math." + n.attr

    def bin(self, op, x, y):
        k = type(op).__name__
        require(k in OPS, k)
        self.used.add(k)
        return f"(op {q(k)} {x} {y})"

    def expr(self, n):
        e = self.expr
        sym = self.symbol(n)
        if (
            isinstance(n, ast.Attribute)
            and n.attr == "maxsize"
            and isinstance(n.value, ast.Name)
            and self.imports.get(n.value.id) == "sys"
            and n.value.id not in self.names
        ):
            self.used.add("sys.maxsize")
            return literal(2**63 - 1)
        if sym in ("math.pi", "math.e", "math.inf"):
            self.used.add(sym)
            return literal(getattr(math, sym[5:]))
        match n:
            case ast.Constant(value=v):
                return literal(v)
            case ast.Name(id=x):
                if x in self.names:
                    return f"(varE {q(x)})"
                require(x in self.constants, "unresolved global " + x)
                return literal(self.constants[x])
            case ast.BinOp(left=l, op=op, right=r):
                return self.bin(op, e(l), e(r))
            case ast.UnaryOp(op=op, operand=x):
                fn = {ast.Not: "not", ast.USub: "neg", ast.Invert: "invert"}.get(type(op))
                require(fn, "unary " + type(op).__name__)
                return f"(call {q(fn)} [{e(x)}])"
            case ast.Compare(left=x, ops=ops, comparators=ys):
                # Expressions are side-effect free in this fragment.
                prev = [x] + ys
                cmps = [self.bin(o, e(a), e(b)) for o, a, b in zip(ops, prev[:-1], ys, strict=True)]
                code = cmps.pop()
                for test in reversed(cmps):
                    code = f"(cond {test} {code} (lit (.b false)))"
                return code
            case ast.BoolOp(op=op, values=vs):
                code = e(vs[-1])
                for v in vs[-2::-1]:
                    t = e(v)
                    code = (
                        f"(cond {t} {code} {t})"
                        if isinstance(op, ast.And)
                        else f"(cond {t} {t} {code})"
                    )
                return code
            case ast.IfExp(test=p, body=a, orelse=b):
                return f"(cond {e(p)} {e(a)} {e(b)})"
            case ast.List(elts=values) | ast.Tuple(elts=values):
                require(
                    not any(
                        isinstance(x, (ast.List, ast.ListComp, ast.Tuple, ast.Dict)) for x in values
                    ),
                    "nested container",
                )
                require(
                    not any(isinstance(x, ast.Constant) and type(x.value) is bool for x in values),
                    "boolean sequence",
                )
                return f'(call "vec" {ls(map(e, values))})'
            case ast.Dict():
                try:
                    return literal(ast.literal_eval(n))
                except (TypeError, ValueError):
                    raise Unsupported("nonliteral dictionary") from None
            case ast.Subscript(value=x, slice=ast.Slice(lower=k, upper=None, step=None)) if k:
                return f'(call "tail" [{e(x)}, {e(k)}])'
            case ast.ListComp():
                return self.generator(n, "list")
            case ast.Subscript(value=x, slice=k):
                return f'(call "item" [{e(x)}, {e(k)}])'
            case ast.Attribute(value=x, attr=k):
                return f'(call "item" [{e(x)}, {literal(k)}])'
            case ast.Call(func=fn, args=args, keywords=[]):
                name = self.symbol(fn)
                if name == self.f.name:
                    self.used.add("recursion")
                    return f"(invoke recur {ls(map(e, args))})"
                if (
                    name in ("all", "any", "sum")
                    and len(args) == 1
                    and isinstance(args[0], ast.GeneratorExp)
                ):
                    return self.generator(args[0], name)
                if name in self.helpers:
                    self.dependencies[name] = self.helpers[name]
                    self.used.add("linked")
                    helper = self.helpers[name]
                    require(
                        not any(
                            isinstance(t, (ast.Subscript, ast.Attribute))
                            and isinstance(t.ctx, ast.Store)
                            or isinstance(t, ast.Call)
                            and isinstance(t.func, ast.Attribute)
                            for t in ast.walk(helper)
                        ),
                        "effectful helper",
                    )
                    return f"(readOnly dependency {ls(map(e, args))})"
                if name == "isinstance" and len(args) == 2:
                    ts = args[1].elts if isinstance(args[1], ast.Tuple) else [args[1]]
                    tags = [self.symbol(t) for t in ts]
                    require(
                        set(tags) <= set("int list tuple bool float str dict".split()), "type test"
                    )
                    return f'(call "isinstance" [{e(args[0])},{literal(",".join(tags))}])'
                if isinstance(fn, ast.Attribute) and fn.attr == "count" and len(args) == 1:
                    return f'(call "count" [{e(fn.value)}, {e(args[0])}])'
                require(name in CALLS, "call " + ast.unparse(fn))
                self.used.add(name)
                return f"(call {q(name)} {ls(map(e, args))})"
            case _:
                raise Unsupported("expression " + type(n).__name__)

    def generator(self, n, mode):
        require(
            not isinstance(n.elt, (ast.ListComp, ast.List, ast.Tuple, ast.Dict)), "nested container"
        )
        require(len(n.generators) == 1, "nested generator")
        g = n.generators[0]
        require(
            not g.ifs and not g.is_async and isinstance(g.target, ast.Name), "filtered generator"
        )
        tuple_iter = isinstance(g.iter, ast.Tuple)
        items = ls(map(self.expr, g.iter.elts)) if tuple_iter else self.expr(g.iter)
        names = self.names
        self.names = names | {g.target.id}
        value = self.expr(n.elt)
        self.names = names
        fold = "tupleFold" if tuple_iter else "comprehension"
        return f"({fold} {q(mode)} {q(g.target.id)} {items} {value})"

    def put(self, target, value):
        e = self.expr
        match target:
            case ast.Name(id=x):
                return f"(assign [{q(x)}] [{value}])"
            case ast.Subscript(value=x, slice=k):
                return f"(mutate {e(x)} (some {e(k)}) {value} false)"
            case ast.Attribute(value=x, attr=k):
                return f"(mutate {e(x)} (some {literal(k)}) {value} false)"
        raise Unsupported("assignment " + type(target).__name__)

    def statement(self, n):
        e = self.expr
        self.used.add(type(n).__name__)
        tag = q(f"${n.lineno}.{n.col_offset}")
        match n:
            case ast.Return(value=v):
                return f"(ret {e(v) if v else literal(None)})"
            case ast.Raise(exc=ast.Call(func=fn, args=xs, keywords=[]), cause=None):
                name = self.symbol(fn)
                require(
                    name in ERRORS and all(self.safe_message(t) for t in xs), "raise expression"
                )
                return f"(fail {q(name)})"
            case ast.Assert(test=p, msg=msg):
                require(msg is None or self.safe_message(msg), "assertion message")
                return f'(branch {e(p)} (seq []) (fail "AssertionError"))'
            case ast.If(test=p, body=y, orelse=no):
                return f"(branch {e(p)} {self.block(y)} {self.block(no)})"
            case ast.While(test=p, body=b, orelse=[]):
                return f"(loop {self.limit} {tag} {e(p)} {self.block(b)})"
            case ast.For(
                target=ast.Tuple(elts=[ast.Name(id=i), ast.Name(id=x)]),
                iter=ast.Call(func=fn, args=[it], keywords=[]),
                body=b,
                orelse=[],
            ) if self.symbol(fn) == "enumerate":
                count = f"(assign [{q(i)}] [varE {q(f'${n.lineno}.{n.col_offset}index')}])"
                return f"(each {self.limit} {tag} {q(x)} {e(it)} (seq [{count}, {self.block(b)}]))"
            case ast.For(target=ast.Name(id=x), iter=items, body=b, orelse=[]):
                return f"(each {self.limit} {tag} {q(x)} {e(items)} {self.block(b)})"
            case ast.Match(subject=sub, cases=cases) if isinstance(sub, ast.Name):
                code = "(seq [])"
                for c in reversed(cases):
                    require(
                        not c.guard
                        and isinstance(c.pattern, ast.MatchValue)
                        and isinstance(c.pattern.value, ast.Constant),
                        "match pattern",
                    )
                    code = f'(branch (op "Eq" {e(sub)} {e(c.pattern.value)}) {self.block(c.body)} {code})'
                return code
            case ast.Assign(targets=[ast.Tuple(elts=xs)], value=ast.Tuple(elts=vs)):
                require(
                    len(xs) == len(vs) and all(isinstance(x, ast.Name) for x in xs), "unpacking"
                )
                return f"(assign {ls(q(x.id) for x in xs)} {ls(map(e, vs))})"
            case ast.Assign(targets=[t], value=v) | ast.AnnAssign(target=t, value=v):
                return self.put(t, e(v))
            case ast.Assign(targets=ts, value=ast.Constant(value=v)) if type(v) in (int, float):
                return "(seq " + ls(self.put(t, literal(v)) for t in ts) + ")"
            case ast.AugAssign(target=t, op=op, value=v):
                require(
                    not (
                        isinstance(t, ast.Name)
                        and any(
                            a.arg == t.id and ast.unparse(a.annotation) == "list[int]"
                            for a in self.f.args.args
                            if a.annotation
                        )
                    ),
                    "in-place list operation",
                )
                require(
                    not any(
                        isinstance(x, ast.Call)
                        and self.symbol(x.func) in ("range", "list")
                        or isinstance(x, ast.List)
                        for a in ast.walk(self.f)
                        if isinstance(a, ast.Assign)
                        and isinstance(t, ast.Name)
                        and any(isinstance(k, ast.Name) and k.id == t.id for k in a.targets)
                        for x in [a.value]
                    ),
                    "in-place container",
                )
                return self.put(t, self.bin(op, e(t), e(v)))
            case ast.Expr(
                value=ast.Call(func=ast.Attribute(value=x, attr=method), args=[arg], keywords=[])
            ) if method in ("append", "pop"):
                k, v, pop = (
                    ("none", e(arg), "false")
                    if method == "append"
                    else ("(some " + e(arg) + ")", literal(None), "true")
                )
                return f"(mutate {e(x)} {k} {v} {pop})"
            case ast.Pass() | ast.Expr(value=ast.Constant(value=str())):
                return "(seq [])"
            case _:
                raise Unsupported("statement " + type(n).__name__)

    def safe_message(self, n):
        # Formatting is unobservable on total primitive values. Reject custom calls.
        if isinstance(n, ast.Constant):
            return True
        if isinstance(n, ast.Name):
            return n.id in self.names
        if isinstance(n, ast.JoinedStr):
            return all(self.safe_message(v) for v in n.values)
        if isinstance(n, ast.FormattedValue) and not n.format_spec:
            v = n.value
            return self.safe_message(v) or (
                isinstance(v, ast.Attribute)
                and v.attr == "__name__"
                and isinstance(v.value, ast.Call)
                and self.symbol(v.value.func) == "type"
                and len(v.value.args) == 1
                and not v.value.keywords
                and isinstance(v.value.args[0], ast.Name)
            )
        return False

    def block(self, body):
        parts = []
        for i, n in enumerate(body):
            # Erase only a diagnostic f-string immediately consumed by a raise.
            if (
                isinstance(n, ast.Assign)
                and len(n.targets) == 1
                and isinstance(n.targets[0], ast.Name)
                and isinstance(n.value, ast.JoinedStr)
                and i + 1 < len(body)
                and isinstance(body[i + 1], ast.Raise)
                and isinstance(body[i + 1].exc, ast.Call)
                and [ast.unparse(x) for x in body[i + 1].exc.args] == [n.targets[0].id]
                and self.safe_message(n.value)
            ):
                self.used.add("diagnostic")
                continue
            parts.append(self.statement(n))
        return "(seq " + ls(parts) + ")"

    def generate(self, key):
        require(re.fullmatch("[a-z][a-zA-Z0-9_]*", key), "Lean identifier")
        code = self.block(self.f.body)
        arg = "recur" if "recursion" in self.used else "_"
        if self.dependencies:
            require(len(self.dependencies) == 1, "multiple callees")
            dep = Compiler(self.m, next(iter(self.dependencies.values())), self.limit)
            dep.helpers = {}
            helper = dep.generate(key + "Dep")
            return (
                helper
                + f"""def {key}With (dependency : List V → S) : Fn :=
  routine {ls(map(q, self.params))} (fun {arg} => {code})
def {key} := {key}With (target {key}Dep 128)
theorem {key}_preserves (depth : Nat) :
    source ({key}With (source {key}Dep 128)) depth = target {key} depth :=
  linked {key}Dep {key}With 128 depth
#print axioms {key}_preserves
"""
            )
        return f"""def {key} : Fn := routine {ls(map(q, self.params))} (fun {arg} =>
  {code})
theorem {key}_preserves (depth : Nat) : source {key} depth = target {key} depth :=
  link {key} depth
#print axioms {key}_preserves
"""


HEADER = """import PyLean.Runtime
open PyLean.Machine PyLean.Py
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
"""


def select(m, name):
    fs = [x for x in m.body if isinstance(x, ast.FunctionDef) and x.name == name]
    require(len(fs) == 1, "expected one binding")
    return fs[0]


if __name__ == "__main__":
    import argparse

    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("file", type=Path)
    parser.add_argument("function")
    args = parser.parse_args()
    m = ast.parse(args.file.read_bytes())
    print(HEADER + Compiler(m, select(m, args.function)).generate("extracted"))
