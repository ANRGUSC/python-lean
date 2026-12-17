"""Directed differential controls outside the transfer populations."""

import ast
from itertools import product
from pathlib import Path
from tempfile import TemporaryDirectory

from .compiler import ls, select, val
from .extended import Extended, PREAMBLE, compile_file
from .transfer import DEST, check_batch, observe

FLOATS = [
    0.0,
    -0.0,
    5e-324,
    -5e-324,
    0.5,
    1.5,
    2.5,
    -1.5,
    -2.5,
    2.0**53,
    -(2.0**53),
    1.7976931348623157e308,
    float("inf"),
    float("-inf"),
    float("nan"),
]
SHARED = [3, 1, 2]
CASES = (
    [
        ("def probe(x): return " + expr, [[x] for x in FLOATS])
        for expr in [
            "+x",
            "int(x)",
            "round(x)",
            "math.ceil(x)",
            "math.floor(x)",
            "math.trunc(x)",
            "math.isnan(x)",
        ]
    ]
    + [
        (
            "def probe(x,n): return x " + op + " n",
            list(product(FLOATS, [-(2**53 + 1), 0, 2**53 + 1, 10**350])),
        )
        for op in ["<", "==", ">="]
    ]
    + [
        (
            """def probe(x, y):
    z = x
    z += [7]
    z.reverse()
    z[0], z[-1] = z[-1], z[0]
    try:
        y[len(y)] = 2
    except IndexError:
        y.sort()
    return x""",
            [[SHARED, SHARED], [SHARED, []]],
        ),
        (
            """def probe(d):
    old = d
    try:
        d["a"] = 7
        return d["b"]
    except KeyError:
        return old.get("a", 0)""",
            [[{}], [{"a": 3, "b": 1}]],
        ),
        (
            """def probe(a,b):
    return a == b""",
            [[{"b": 0, "a": 2}, {"a": 2, "b": 0}]],
        ),
        (
            """def a(x): return x
def b(x): return a(x)
def c(x): return len(x)
def probe(x):
    y = b(x)
    y.append(5)
    return c(x)""",
            [[[]], [[2, 4]]],
        ),
        (
            """def probe(x):
    n = 0
    for i, t in enumerate(x):
        if t < 0: continue
        if t > 8: break
        n += t*i
    return n""",
            [[[]], [[1, -2, 5, 9, 1]]],
        ),
        (
            """def probe(x):
    return sum(i for i in x if i > 0)""",
            [[[1, -2, 3]], [[]]],
        ),
        ("def probe(x): return 1 if x <= 0 else x * probe(x-1)", [[0], [9]]),
        ("def probe(x): return math.pow(x,-1)", [[0.0], [-0.0], [3.0]]),
        ("def probe(x,y,z): return pow(x,y,z)", [[4, 6, 3], [-4, 5, -7], [1, 2, 0]]),
        ("def probe(x,y): return div(x,y)\ndef div(a,b): return a // b", [[2, 0], [-7, 2]]),
        (
            "def probe(x,a,b,c): return x[a:b:c]",
            list(product(["Aβ🚀", [3, 1, 0]], [None, -5, 2], [None, -1, 4], [-2, 0, 1])),
        ),
    ]
)


def inputs(args):
    seen, args_lean = {}, []
    for x in args:
        if isinstance(x, (list, dict)):
            if id(x) in seen:
                args_lean.append(f".ref {seen[id(x)]}")
                continue
            seen[id(x)] = len(seen)
        args_lean.append(val(x))
    return ls(args_lean)


def main():
    codes, answers, keys = [], {}, []
    for i, (body, probes) in enumerate(CASES):
        src = "import math\n" + body
        tree = ast.parse(src)
        key = f"case{i}"
        keys.append(key)
        codes.append(Extended(tree, select(tree, "probe")).generate(key))
        env = {}
        exec(src, env)
        for j, args in enumerate(probes):
            probe = f"{key}.{j}"
            answers[probe] = observe(env["probe"], args)
            codes.append(
                f'#eval IO.println ("@{probe} " ++ displayE (target {key} 128 {inputs(args)}))\n'
            )
    with TemporaryDirectory() as td:
        p = Path(td) / "counter.py"
        p.write_text(
            "class Counter:\n    def tick(self):\n        self.n += 1\n        return self.n\n"
        )
        klass = {}
        exec(p.read_text(), klass)
        obj = klass["Counter"]()
        obj.n = 3
        reply = obj.tick()
        answers["obj.0"] = f"i{reply}|{{sn={obj.n}}}"
        keys.append("extracted")
        codes.append(compile_file(p, "Counter.tick").removeprefix(PREAMBLE))
        codes.append(
            '#eval IO.println ("@obj.0 " ++ displayE (target extracted 128 [.fields true [("sn",3)]]))\n'
        )
    DEST.mkdir(exist_ok=True, parents=True)
    got, _ = check_batch(codes, PREAMBLE, DEST / "directed.lean", keys)
    failures = [(k, v, got.get(k)) for k, v in answers.items() if got.get(k) != v or "!" in v]
    if failures or got.keys() != answers.keys():
        raise ValueError(failures[:5])
    print(f"{len(keys)} certificates and {len(answers)} matching directed observations")


if __name__ == "__main__":
    main()
