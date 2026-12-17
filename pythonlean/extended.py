"""Second compiler path. Preserve the archived compiler for paired ablation."""

import ast
import argparse
from pathlib import Path
import re

from .compiler import Compiler, ERRORS, HEADER, OPS, Unsupported, literal, ls, q, require, select

PREAMBLE = HEADER.replace("PyLean.Runtime", "PyLean.Extended")
LIBRARY = {
    "str": 1,
    "chr": 1,
    "ord": 1,
    "round": 1,
    "int": 1,
    "len": 1,
    "divmod": 2,
    **{"math." + k: 1 for k in "trunc ceil floor isfinite isinf isnan factorial".split()},
    "math.gcd": 2,
    "math.pow": 2,
}
METHODS = dict(lower=0, upper=0, strip=0, isdigit=0, isalpha=0, startswith=1, endswith=1, get=2)
WATCH = {"loop", "slice", "filtered", "string", "catch", "control", "link", "math", "mutable"}


def api(name, args):
    return f"(callE {q(name)} {ls(args)})"


class Extended(Compiler):
    """Compile explicit full-arity calls on builtin data and plain records."""

    def __init__(self, m, f, limit=1024, disabled=()):
        super().__init__(m, f, limit)
        self.disabled = set(disabled)
        self.loop_depth = 0
        self.in_helper = False
        self.graph = []
        for n in m.body:
            if (
                isinstance(n, ast.AnnAssign)
                and isinstance(n.target, ast.Name)
                and isinstance(n.value, ast.Constant)
                and type(n.value.value) in (int, float, bool)
            ):
                self.constants[n.target.id] = n.value.value
        # A local cannot hide a library in the emitted expression.
        require(all(x.isidentifier() for x in self.params), "argument")
        self.read_only = not any(
            isinstance(a, (ast.Subscript, ast.Attribute))
            and isinstance(a.ctx, (ast.Store, ast.Del))
            or isinstance(a, ast.AugAssign)
            and isinstance(a.op, (ast.Add, ast.Mult))
            or isinstance(a, ast.Call)
            and isinstance(a.func, ast.Attribute)
            and a.func.attr in {"append", "pop", "sort", "reverse"}
            for a in ast.walk(f)
        )
        self.iter_sites = set()
        for n in ast.walk(f):
            if isinstance(n, (ast.For, ast.comprehension)):
                self.iter_sites.add(id(n.iter))
            if (
                isinstance(n, ast.Call)
                and self.symbol(n.func)
                in (
                    "sum",
                    "all",
                    "any",
                    "list",
                    "sorted",
                    "len",
                    "min",
                    "max",
                    "enumerate",
                    "reversed",
                )
                and len(n.args) == 1
            ):
                self.iter_sites.add(id(n.args[0]))
            if isinstance(n, ast.Call) and isinstance(n.func, ast.Name):
                require(n.func.id not in self.names, "dynamic callable")

    def feature(self, k):
        require(k not in self.disabled, "disabled " + k)
        self.used.add(k)

    def bin(self, op, x, y):
        name = type(op).__name__
        require(name in OPS or name in ("Is", "IsNot"), name)
        self.used.add(name)
        return f"(binE {q(name)} {x} {y})"

    def expr(self, n):
        e = self.expr
        if isinstance(n, ast.Compare) and any(isinstance(o, (ast.Is, ast.IsNot)) for o in n.ops):
            require(
                len(n.ops) == 1
                and isinstance(n.comparators[0], ast.Constant)
                and n.comparators[0].value is None,
                "identity",
            )
        if isinstance(n, ast.List):
            require(
                not any(
                    isinstance(a, (ast.List, ast.ListComp, ast.Tuple, ast.Dict))
                    or isinstance(a, ast.Constant)
                    and type(a.value) is not int
                    for a in n.elts
                ),
                "non-integer vector",
            )
            return api("intVector", [e(x) for x in n.elts])
        if isinstance(n, ast.Tuple):
            raise Unsupported("first-class tuple")
        if (
            isinstance(n, ast.Compare)
            and len(n.ops) == 1
            and isinstance(n.ops[0], (ast.In, ast.NotIn))
            and isinstance(n.comparators[0], ast.Tuple)
        ):
            return self.bin(n.ops[0], e(n.left), super().expr(n.comparators[0]))
        if isinstance(n, ast.Subscript):
            if isinstance(n.slice, ast.Slice):
                self.feature("slice")
                return api(
                    "slice",
                    [
                        e(n.value),
                        *(
                            e(v) if v else literal(None)
                            for v in (n.slice.lower, n.slice.upper, n.slice.step)
                        ),
                    ],
                )
            return api("item", [e(n.value), e(n.slice)])
        if isinstance(n, ast.Call) and not n.keywords:
            name = self.symbol(n.func)
            if name == self.f.name and self.read_only:
                return super().expr(n).replace("invoke recur ", "preserveRef recur ", 1)
            if name == "pow" and len(n.args) == 3:
                self.feature("math")
                return api("powmod", list(map(e, n.args)))
            if name == "range":
                require(id(n) in self.iter_sites, "range as a first-class value")
            if name in self.helpers:
                self.feature("link")
                c = super().expr(n)
                i = list(self.dependencies).index(name)
                return c.replace("readOnly dependency ", f"preserveRef dep{i} ", 1)
            if name == "divmod" and not getattr(n, "unpacked", False):
                raise Unsupported("first-class divmod result")
            if name in LIBRARY:
                require(len(n.args) == LIBRARY[name], "library arity " + name)
                if name.startswith("math.") or name in {"round", "divmod"}:
                    self.feature("math")
                elif name in {"chr", "str", "ord"}:
                    self.feature("string")
                return api(name, list(map(e, n.args)))
            if isinstance(n.func, ast.Attribute) and n.func.attr in METHODS:
                fn = n.func.attr
                self.feature("mutable" if fn == "get" else "string")
                require(len(n.args) == METHODS[fn], "method arity " + fn)
                return api(fn, [e(n.func.value), *map(e, n.args)])
            if name == "isinstance" and n.args and isinstance(n.args[0], ast.Name):
                # Keep the scalar/list/record type tests implemented by Runtime.
                self.used.add("typecase")
        if isinstance(n, ast.Attribute):
            require(not n.attr.startswith("__"), "special attribute")
        if isinstance(n, ast.Dict) and len(n.keys) == 0:
            return literal({})
        if isinstance(n, ast.UnaryOp) and isinstance(n.op, ast.UAdd):
            return api("pos", [e(n.operand)])
        return super().expr(n)

    def generator(self, n, mode):
        require(len(n.generators) == 1, "nested generator")
        g = n.generators[0]
        require(not g.is_async and isinstance(g.target, ast.Name), "generator binding")
        if isinstance(g.iter, ast.Tuple):
            return super().generator(n, mode)
        require(
            not isinstance(n.elt, (ast.ListComp, ast.List, ast.Tuple, ast.Dict)), "nested container"
        )
        if g.ifs:
            self.feature("filtered")
        it = self.expr(g.iter)
        before = self.names
        self.names = before | {g.target.id}
        try:
            pred = literal(True)
            for p in reversed(g.ifs):
                pred = f"(cond {self.expr(p)} {pred} {literal(False)})"
            return f"(iterE {q(mode)} {q(g.target.id)} {it} {pred} {self.expr(n.elt)})"
        finally:
            self.names = before

    def statement(self, n):
        self.used.add(type(n).__name__)
        e = self.expr

        def code(c):
            return f"(.branch active {c} (.step id))"

        tag = f"\u0024{n.lineno}.{n.col_offset}"
        if (
            isinstance(n, ast.AugAssign)
            and isinstance(n.target, ast.Name)
            and isinstance(n.op, (ast.Add, ast.Mult))
        ):
            op = type(n.op).__name__
            self.used.add(op)
            return f"(augment {q(n.target.id)} {q(op)} {e(n.value)} {str(bool(self.in_helper)).lower()})"
        if isinstance(n, (ast.Break, ast.Continue)):
            require(self.loop_depth > 0, "control outside loop")
            self.feature("control")
            return '(fail "!break")' if isinstance(n, ast.Break) else '(fail "!continue")'
        if isinstance(n, (ast.While, ast.For)) and not n.orelse:
            self.feature("loop")
            self.loop_depth += 1
            try:
                body = self.block(n.body)
                if isinstance(n, ast.While):
                    return code(
                        f'(seq [(loop {self.limit} {q(tag)} {e(n.test)} (seq [{body}, resetCtrl "!continue"])), resetCtrl "!break"])'
                    )
                if isinstance(n.target, ast.Name):
                    it = n.iter
                    if (
                        isinstance(it, ast.Call)
                        and self.symbol(it.func) == "reversed"
                        and len(it.args) == 1
                        and not it.keywords
                    ):
                        require(
                            not any(
                                isinstance(a, (ast.Subscript, ast.Attribute))
                                and isinstance(a.ctx, (ast.Store, ast.Del))
                                or isinstance(a, ast.AugAssign)
                                or isinstance(a, ast.Call)
                                and isinstance(a.func, ast.Attribute)
                                for c in n.body
                                for a in ast.walk(c)
                            ),
                            "reversed iteration with possible mutation",
                        )
                        itexpr = api("reversed", [e(it.args[0])])
                    else:
                        itexpr = e(it)
                    name = n.target.id
                elif (
                    isinstance(n.target, ast.Tuple)
                    and len(n.target.elts) == 2
                    and all(isinstance(v, ast.Name) for v in n.target.elts)
                    and isinstance(n.iter, ast.Call)
                    and self.symbol(n.iter.func) == "enumerate"
                    and not n.iter.keywords
                    and len(n.iter.args) == 1
                ):
                    i, name = (x.id for x in n.target.elts)
                    require(i != name, "repeated binder")
                    itexpr = e(n.iter.args[0])
                    body = f"(seq [assign [{q(i)}] [varE {q(tag + 'index')}], {body}])"
                else:
                    raise Unsupported("loop binding")
                return code(f"(eachE {self.limit} {q(tag)} {q(name)} {itexpr} {body})")
            finally:
                self.loop_depth -= 1
        if isinstance(n, ast.Try):
            self.feature("catch")
            require(len(n.handlers) == 1 and not n.orelse and not n.finalbody, "handler blocks")
            h = n.handlers[0]
            require(h.type is not None and not h.name, "handler binding")
            tags = [
                self.symbol(x) for x in (h.type.elts if isinstance(h.type, ast.Tuple) else [h.type])
            ]
            require(all(x in ERRORS for x in tags), "exception type")
            return code(
                f"(seq [{self.block(n.body)},catchE {ls(map(q, tags))} {self.block(h.body)}])"
            )
        if (
            isinstance(n, ast.Assign)
            and len(n.targets) == 1
            and isinstance(n.targets[0], ast.Tuple)
        ):
            left = n.targets[0].elts
            if (
                isinstance(n.value, ast.Tuple)
                and len(left) == len(n.value.elts)
                and all(isinstance(x, (ast.Name, ast.Attribute, ast.Subscript)) for x in left)
            ):
                if not all(isinstance(x, ast.Name) for x in left):
                    self.feature("mutable")
                    names = [tag + str(i) for i in range(len(left))]
                    init = f"(assign {ls(map(q, names))} {ls(map(e, n.value.elts))})"
                    return (
                        "(seq "
                        + ls(
                            [init]
                            + [
                                self.put(t, f"(varE {q(v)})")
                                for t, v in zip(left, names, strict=True)
                            ]
                        )
                        + ")"
                    )
            if all(isinstance(x, ast.Name) for x in left) and not isinstance(n.value, ast.Tuple):
                if isinstance(n.value, ast.Call) and self.symbol(n.value.func) == "divmod":
                    n.value.unpacked = True
                return f"(unpackE {ls(q(x.id) for x in left)} {e(n.value)})"
        if isinstance(n, ast.AnnAssign) and n.value is None and isinstance(n.target, ast.Name):
            return "(seq [])"
        if isinstance(n, ast.Expr) and isinstance(n.value, ast.Call):
            c = n.value
            if (
                isinstance(c.func, ast.Attribute)
                and c.func.attr in ("sort", "reverse")
                and not c.args
                and not c.keywords
            ):
                self.feature("mutable")
                return f"(reorder {e(c.func.value)} {str(c.func.attr == 'sort').lower()})"
        if (
            isinstance(n, ast.Raise)
            and isinstance(n.exc, ast.Name)
            and n.cause is None
            and self.symbol(n.exc) in ERRORS
        ):
            return f"(fail {q(n.exc.id)})"
        return super().statement(n).replace("(mutate ", "(mutateE ", 1)

    def generate(self, key, trail=()):
        require(re.fullmatch("[a-z][a-zA-Z0-9_]*", key), "Lean identifier")
        require(self.f.name not in trail and len(trail) < 8, "recursive dependency graph")
        if trail:
            require(
                not any(
                    isinstance(x, (ast.AugAssign, ast.Delete))
                    for x in ast.walk(self.f)
                    if not isinstance(getattr(x, "target", None), ast.Name)
                ),
                "effectful helper",
            )
        self.in_helper = bool(trail)
        body = self.block(self.f.body)
        require(not {"catch", "diagnostic"} <= self.used, "observable diagnostic")
        recur = "recur" if "recursion" in self.used else "_"
        main = f"routineE {ls(map(q, self.params))} (fun {recur} => {body})"
        self.graph.append(self.f)
        if not self.dependencies:
            return f"""def {key} : Fn := {main}
abbrev {key}Src := source {key}
theorem {key}_preserves (depth : Nat) : {key}Src depth = target {key} depth :=
  link {key} depth
#print axioms {key}_preserves
"""
        pieces = []
        deps = []
        for i, f in enumerate(self.dependencies.values()):
            sub = type(self)(self.m, f, self.limit, self.disabled)
            name = key + "D" + str(i)
            pieces.append(sub.generate(name, trail + (self.f.name,)))
            self.used.update(sub.used)
            self.graph.extend(sub.graph)
            deps.append(name)
        bind = " ".join(f"dep{i}" for i in range(len(deps)))
        targets = " ".join(f"(target {d} 128)" for d in deps)
        sources = " ".join(f"({d}Src 128)" for d in deps)
        # Src abbreviates the source interpretation including transitive callees.
        lemmas = ", ".join(d + "_preserves 128" for d in deps)
        return (
            "".join(pieces)
            + f"""def {key}With ({bind} : List V → S) : Fn := {main}
def {key} := {key}With {targets}
abbrev {key}Src := source ({key}With {sources})
theorem {key}_preserves (depth : Nat) : {key}Src depth = target {key} depth := by
  unfold {key}Src {key}
  rw [{lemmas}, link]
#print axioms {key}_preserves
"""
        )


def compile_file(path, selector):
    tree = ast.parse(path.read_bytes())
    if "." in selector:
        cls, selector = selector.split(".")
        classes = [x for x in tree.body if isinstance(x, ast.ClassDef) and x.name == cls]
        require(
            len(classes) == 1
            and not classes[0].decorator_list
            and not classes[0].bases
            and not classes[0].keywords,
            "plain record class",
        )
        fn = select(classes[0], selector)
    else:
        fn = select(tree, selector)
    return PREAMBLE + Extended(tree, fn).generate("extracted")


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("file", type=Path)
    parser.add_argument("function")
    args = parser.parse_args()
    print(compile_file(args.file, args.function))
