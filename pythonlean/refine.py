"""Post-evaluation regressions. Never replace a frozen transfer report."""

import argparse
from copy import deepcopy
import ast
from itertools import product
from pathlib import Path
import json
from .compiler import select, ls, val, q
from .corpus import save
from .extended import Extended, PREAMBLE
from .panel import subjects
from .transfer import ARCHIVE, DEST, check_batch, load_definition, observe, encode

HEADER = PREAMBLE.replace("PyLean.Extended", "PyLean.Streaming")


def character_views(root):
    """Only optimize list(str(...)) used solely by len or integer indexing."""
    parents = {child: par for par in ast.walk(root) for child in ast.iter_child_nodes(par)}
    for st in root.body:
        match st:
            case ast.Assign(
                targets=[ast.Name(id=name)],
                value=ast.Call(
                    func=ast.Name(id="list"),
                    args=[ast.Call(func=ast.Name(id="str"), args=[_], keywords=[])],
                    keywords=[],
                ),
            ):
                pass
            case _:
                continue
        for n, p in parents.items():
            if not isinstance(n, ast.Name) or n.id != name or n is st.targets[0]:
                continue
            if (
                isinstance(p, ast.Subscript)
                and isinstance(p.ctx, ast.Load)
                and p.value is n
                and not isinstance(p.slice, ast.Slice)
            ):
                continue
            if (
                isinstance(p, ast.Call)
                and isinstance(p.func, ast.Name)
                and p.func.id == "len"
                and p.args == [n]
                and not p.keywords
            ):
                continue
            break
        else:
            yield id(st.value)


class Refined(Extended):
    def __init__(self, m, f, limit=1024, disabled=()):
        super().__init__(m, f, limit, disabled)
        self.views = (
            set(character_views(f))
            if not self.helpers.keys() & {"str", "list", "len"}
            and not self.names & {"str", "list", "len"}
            else set()
        )
        # An integer literal is not an iterable. It cannot extend a list
        # via +=, so these updates alone do not make a recursive call effectful.
        if not any(
            isinstance(n, (ast.Attribute, ast.Subscript))
            and isinstance(n.ctx, (ast.Store, ast.Del))
            or isinstance(n, ast.AugAssign)
            and not (
                isinstance(n.target, ast.Name)
                and isinstance(n.op, (ast.Add, ast.Sub))
                and isinstance(n.value, ast.Constant)
                and type(n.value.value) is int
            )
            or isinstance(n, ast.Call)
            and isinstance(n.func, ast.Attribute)
            for n in ast.walk(f)
        ):
            self.read_only = True

    def streamed_sum(self, n):
        # A binding-independent modulus predicate on an integer range.
        g = n.generators[0]
        if (
            not isinstance(g.iter, ast.Call)
            or self.symbol(g.iter.func) != "range"
            or g.iter.keywords
            or len(g.ifs) != 1
            or not isinstance(n.elt, ast.Name)
            or n.elt.id != g.target.id
        ):
            return None
        match g.ifs[0]:
            case ast.Compare(
                left=ast.BinOp(left=lhs, op=ast.Mod(), right=ast.Name(id=k)),
                ops=[op],
                comparators=[rhs],
            ) if isinstance(op, (ast.Eq, ast.NotEq)) and k == g.target.id:
                if any(
                    isinstance(x, ast.Name) and x.id == k for y in [lhs, rhs] for x in ast.walk(y)
                ):
                    return None
                self.used.add("stream")
                pred = f"(remainderFilter {self.expr(lhs)} {self.expr(rhs)} {str(isinstance(op, ast.NotEq)).lower()})"
                return f"(reduceRange {ls(map(self.expr, g.iter.args))} {pred})"
        return None

    def generator(self, n, mode):
        it = super().generator(n, mode)
        if mode == "sum" and it.startswith('(iterE "sum" '):
            streaming = self.streamed_sum(n)
            if streaming:
                return streaming
            self.used.add("compensation")
            return it.replace('(iterE "sum" ', "(sumE ", 1)
        if mode == "list" and it.startswith('(iterE "list" '):
            fresh = (
                isinstance(n.elt, ast.BinOp)
                and isinstance(n.elt.op, ast.Mult)
                and isinstance(n.elt.left, ast.List)
            )
            return it.replace('(iterE "list" ', "(collectE " + str(fresh).lower() + " ", 1)
        return it

    def put(self, target, value):
        if isinstance(target, ast.Subscript):
            return f"(editCells {self.expr(target.value)} (some {self.expr(target.slice)}) {value})"
        return super().put(target, value)

    def statement(self, n):
        if isinstance(n, ast.Expr) and isinstance(n.value, ast.Call):
            c = n.value
            if (
                isinstance(c.func, ast.Attribute)
                and c.func.attr == "append"
                and len(c.args) == 1
                and not c.keywords
            ):
                return f"(editCells {self.expr(c.func.value)} none {self.expr(c.args[0])})"
        return super().statement(n)

    def expr(self, n):
        if id(n) in self.views:
            self.used.add("character_view")
            return self.expr(n.args[0])
        if isinstance(n, ast.Subscript) and not isinstance(n.slice, ast.Slice):
            return f"(lookupE {self.expr(n.value)} {self.expr(n.slice)})"
        if (
            isinstance(n, ast.Call)
            and self.symbol(n.func) == "len"
            and not n.keywords
            and len(n.args) == 1
        ):
            return f"(sizeE {self.expr(n.args[0])})"
        if isinstance(n, ast.List):
            return f"(gather {ls(map(self.expr, n.elts))})"
        return super().expr(n)

    def bin(self, op, x, y):
        if isinstance(op, (ast.Mod, ast.FloorDiv)):
            self.used.add("divmod")
            return f"(divmodE {q(type(op).__name__)} {x} {y})"
        return super().bin(op, x, y)


class Current(Refined):
    """Keep the earlier repair pass separately reproducible."""

    def expr(self, n):
        if (
            isinstance(n, ast.Call)
            and self.symbol(n.func) == "sum"
            and not n.keywords
            and len(n.args) == 1
            and not isinstance(n.args[0], ast.GeneratorExp)
        ):
            original = super().expr(n)
            prefix = '(call "sum" ['
            if original.startswith(prefix) and original.endswith("])"):
                return f"(listSum {original[len(prefix) : -2]})"
            return original
        return super().expr(n)


def encode_nested(x):
    if type(x) is list and not all(type(i) is int for i in x):
        return "m[" + ",".join(map(encode_nested, x)) + "]"
    return encode(x)


def typed_observation(fn, args):
    first = observe(fn, args)
    if "!unobserved list" not in first:
        return first
    # This extra read is limited to pinned, deterministic, effect-isolated
    # inputs on which the earlier observer could not represent the return.
    xs = deepcopy(args)
    return "|".join(encode_nested(v) for v in [fn(*xs), *xs])


def run(sweep=False):
    codes, keys, expected, previous = [], [], {}, {}
    for split in ("dev", "eval", "humaneval"):
        data = json.loads((ARCHIVE / ("extended-" + split + ".json")).read_text())
        errors = {w["probe"]: w for w in data["witnesses"]}
        failed = {k.split(".")[0] for k in errors}
        budget = {p.split(".")[0] for p, w in errors.items() if "!iteration" in w["lean"]}
        for r, _, m, f in subjects(split):
            k = r["id"]
            if sweep and "reject" in data["rows"][int(k[1:])]:
                continue
            if not sweep and k not in failed:
                continue
            c = Refined(m, f, 16384 if k in budget else 1024)
            codes.append(c.generate(k))
            keys.append(k)
            fn = load_definition(m, f, c)
            for j, args in enumerate(r["calls"]):
                probe = k + "." + str(j)
                if probe not in data["rows"][int(k[1:])]["cases"]:
                    continue
                expected[probe] = typed_observation(fn, args)
                previous[probe] = errors.get(probe)
                codes.append(
                    f'#eval IO.println ("@{probe} " ++ displayCells (target {k} 128 {ls(map(val, args))}))\n'
                )
    missing = keys.copy()
    controls = {
        "shared": "def probe(n):\n    r=[n]\n    t=[r,r]\n    t[0][0]=5\n    return t[1][0]",
        "distinct": "def probe(n):\n    t=[[n]*2 for i in range(2)]\n    t[0][0]=5\n    return t[1][0]",
        "mixed": "def probe(n):\n    a=[n]\n    b=a\n    b.append(0.5)\n    return a",
        "comp": "def probe(n): return sum(1e16 if i==0 else (-1e16 if i==2 else 1.0) for i in range(n))",
    }
    for j, text in enumerate(
        ["range(-8,0)", "range(5,0,-1)", "range(0,1)", "range(1,1)", "range(0,2,0)"]
    ):
        controls["st" + str(j)] = "def probe(n): return sum(i for i in " + text + " if n % i != 1)"
    for k, src in controls.items():
        m = ast.parse(src)
        f = select(m, "probe")
        c = Refined(m, f)
        codes.append(c.generate(k))
        keys.append(k)
        fn = load_definition(m, f, c)
        expected[k + ".0"] = typed_observation(fn, [3])
        codes.append(f'#eval IO.println ("@{k}.0 " ++ displayCells (target {k} 128 [.i 3]))\n')
    # Directed finite binary64 boundary probes test raw bits including signed zero.
    xs = [-9.7, -1.0, -5e-324, -0.0, 0.0, 5e-324, 0.3, 1.0, 8.0, 2.0**53, 1.7976931348623157e308]
    for k, op in (("quo", "//"), ("modulo", "%")):
        m = ast.parse("def probe(x,y): return x " + op + " y")
        f = select(m, "probe")
        c = Refined(m, f)
        codes.append(c.generate(k))
        keys.append(k)
        fn = load_definition(m, f, c)
        for j, args in enumerate(product(xs, [-2.5, -1.0, -0.0, 0.0, 5e-324, 0.1, 1.0, 2.5])):
            probe = k + "." + str(j)
            expected[probe] = typed_observation(fn, args)
            codes.append(
                f'#eval IO.println ("@{probe} " ++ displayCells (target {k} 128 {ls(map(val, args))}))\n'
            )
    DEST.mkdir(exist_ok=True, parents=True)
    stem = "sweep" if sweep else "refinement"
    got, digest = check_batch(codes, HEADER, DEST / (stem + ".lean"), keys)
    assert got.keys() == expected.keys()
    repaired, remaining, regressed, controls = [], [], [], []
    for k, v in got.items():
        same = expected[k] == v and "!" not in v
        if k not in previous:
            if not same:
                controls.append([k, expected[k], v])
        elif previous[k] is not None:
            if same:
                repaired.append(k)
            else:
                remaining.append([k, expected[k], v])
        elif not same:
            regressed.append([k, expected[k], v])
    return dict(
        scope="post-evaluation replay of all prior certificates"
        if sweep
        else "post-evaluation failures only, no new held-out score",
        functions=missing,
        rerun=len(previous),
        repaired=repaired,
        remaining=remaining,
        regressed=regressed,
        directed=len(got) - len(previous),
        directed_errors=controls,
        source_sha256=digest,
    )


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--check", action="store_true")
    p.add_argument(
        "--sweep",
        action="store_true",
        help="Replay every certified program, including previous successes",
    )
    p.add_argument(
        "--emit",
        nargs=2,
        metavar=("PATH", "FUNCTION"),
        help="Generate a standalone Lean module for a top-level definition",
    )
    p.add_argument("--limit", type=int, help="Positive model loop bound for --emit (default 1024)")
    args = p.parse_args()
    if args.emit:
        if args.sweep or args.check or (args.limit is not None and args.limit < 1):
            p.error("--emit requires a positive limit and cannot replay a benchmark")
        path, name = args.emit
        tree = ast.parse(Path(path).read_bytes())
        print(HEADER + Current(tree, select(tree, name), args.limit or 1024).generate("extracted"))
        raise SystemExit
    if args.limit is not None:
        p.error("--limit applies only to --emit")
    out = run(args.sweep)
    filename = "sweep.json" if args.sweep else "refinement.json"
    dest = ARCHIVE.parent / filename
    save(DEST / filename, out)
    if out["regressed"] or out["directed_errors"]:
        raise ValueError(str(out["regressed"] + out["directed_errors"])[:500])
    if args.check:
        if json.loads(dest.read_text()) != out:
            raise ValueError("post-evaluation drift")
    else:
        save(dest, out)
    print(len(out["repaired"]), "repaired", len(out["remaining"]), "remaining")
