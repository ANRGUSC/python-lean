"""Command lowering for full positional invocation on plain data."""

import ast
from copy import copy
from .compiler import ERRORS, literal, ls, q, require
from .refine import Current, HEADER

HEADER = HEADER.replace("PyLean.Streaming", "PyLean.Packages")


class Packages(Current):
    def __init__(self, m, f, limit=1024, disabled=()):
        require(isinstance(f, ast.FunctionDef), "async")
        if f.args.posonlyargs:
            # No kwargs in the call model. Keep the positional order.
            fun = copy(f)
            fun.args = copy(f.args)
            fun.args.args = f.args.posonlyargs + f.args.args
            fun.args.posonlyargs = []
            m = copy(m)
            m.body = [fun if n is f else n for n in m.body]
            f = fun
        super().__init__(m, f, limit, disabled)

    def expr(self, n):
        e = self.expr
        if isinstance(n, ast.JoinedStr):
            out = literal("")
            for part in n.values:
                if isinstance(part, ast.FormattedValue):
                    require(part.conversion in (-1, 115) and not part.format_spec, "format")
                    val = f'(callE "str" [{e(part.value)}])'
                else:
                    val = e(part)
                out = f'(binE "Add" {out} {val})'
            return out
        if isinstance(n, ast.BoolOp):
            out = e(n.values[-1])
            for v in reversed(n.values[:-1]):
                out = f"(lazyBool {str(isinstance(n.op, ast.And)).lower()} {e(v)} {out})"
            return out
        if isinstance(n, ast.Call) and not n.keywords:
            if isinstance(n.func, ast.Attribute):
                op, args = n.func.attr, n.args
                if (
                    op in ("startswith", "endswith")
                    and len(args) == 1
                    and isinstance(args[0], ast.Tuple)
                ):
                    op = "prefixes" if op == "startswith" else "suffixes"
                    args = args[0].elts
                elif len(args) != {
                    "get": 1,
                    "isascii": 0,
                    "replace": 2,
                    "removeprefix": 1,
                    "removesuffix": 1,
                }.get(op):
                    return super().expr(n)
                return f"(packageCall {q(op)} {ls(map(e, [n.func.value, *args]))})"
            if (
                isinstance(n.func, ast.Name)
                and not n.args
                and n.func.id in {"dict", "list", "int", "str", "bool", "float"}
                and n.func.id not in self.names | self.helpers.keys() | self.constants.keys()
                and n.func.id != self.f.name
            ):
                return literal(
                    dict(dict={}, list=[], int=0, str="", bool=False, float=0.0)[n.func.id]
                )
        return super().expr(n)

    def statement(self, n):
        if isinstance(n, ast.Try):
            self.feature("catch")
            require(not n.finalbody, "finally")
            branches = []
            for h in n.handlers:
                require(h.type and not h.name, "handler binding")
                types = h.type.elts if isinstance(h.type, ast.Tuple) else [h.type]
                tags = [self.symbol(t) for t in types]
                require(all(t in ERRORS for t in tags), "handler type")
                branches.append(f"({ls(map(q, tags))}, {self.block(h.body)})")
            other = self.block(n.orelse)
            body = self.block(n.body)
            return f"(.branch active (seq [{body}, dispatch {ls(branches)} {other}]) (.step id))"
        if (
            isinstance(n, ast.Assign)
            and len(n.targets) > 1
            and all(isinstance(t, ast.Name) for t in n.targets)
        ):
            first = n.targets[0]
            parts = [self.put(first, self.expr(n.value))]
            parts.extend(self.put(t, self.expr(first)) for t in n.targets[1:])
            return f"(seq {ls(parts)})"
        return super().statement(n)
