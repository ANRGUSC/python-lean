import ast
import math
import tempfile
from pathlib import Path
import unittest

from pythonlean.compiler import Compiler, Unsupported, HEADER, select
from pythonlean.corpus import lean, evaluations, original, python_call, validate
from pythonlean.programs import generate, ROOT, fetch


class CompilerTests(unittest.TestCase):
    def test_lock(self):
        self.assertEqual((ROOT / "PyLean/Programs.lean").read_text(), generate())

    def test_rejections(self):
        for text in [
            "return evil(x)",
            "return [[i] for i in x]",
            "return x.__class__()",
            "return (lambda: x)()",
            "global n\n n=3",
            "return [y for y in x if y]",
            "return x[::-1]",
            "try: return x\n except: return 0",
            "raise ValueError(log(x))",
        ]:
            with self.subTest(text=text), self.assertRaises(Unsupported):
                m = ast.parse("def f(x):\n " + text)
                Compiler(m, m.body[0]).generate("test")
        with self.assertRaises(Unsupported):
            m = ast.parse("def f(x): return x")
            Compiler(m, m.body[0]).generate("x\n#eval x")

    def test_effects_floats_and_signed_arithmetic(self):
        effects = ROOT / "examples/effects.py"
        patch = ROOT / ".deps/saga75/saga/__init__.py"
        samples = {
            "floor": [[a, b] for a in range(-5, 6) for b in range(-3, 4)],
            "post": [[{"balance": 7}, n] for n in (-2, 0, 9)] + [[{}, 3]],
            "visit": [[[1, 2], i] for i in (-5, -1, 0, 2, 3)],
            "_finish_time": [
                [t, d]
                for t in (0.0, -0.0, -1.0, -(2.0**54), 2.0**53, 1e300, math.inf)
                for d in (0.0, 1.0, 2.0, math.ulp(0.0), 0.5, 1e100)
            ],
        }
        target = HEADER
        expected = {}
        for i, (name, calls) in enumerate(samples.items()):
            k = f"run{i}"
            path = patch if name == "_finish_time" else effects
            m = ast.parse(fetch("saga/__init__.py") if path == patch else path.read_text())
            f = select(m, name)
            target += Compiler(m, f).generate(k) + evaluations(k, calls)
            fn = original(path, m, f)
            for j, args in enumerate(calls):
                expected[f"@{k}.{j}"] = python_call(fn, args)
        with tempfile.TemporaryDirectory() as d:
            p = Path(d) / "Effects.lean"
            p.write_text(target)
            out = lean(p)
            for i in range(len(samples)):
                validate(out, f"run{i}")
            actual = dict(s.split(" ", 1) for s in out.splitlines() if s.startswith("@"))
            self.assertEqual(expected, actual)

    def test_integer_division_rounding(self):
        import random

        rng = random.Random(1729)
        source = "def ratio_test(x,y): return x/y"
        m = ast.parse(source)
        pairs = [
            [0, -1],
            [1, 0],
            [1, 2**1075],
            [3, 2**1075],
            [5, 2**1075],
            [2**1024, 1],
            [2**53 + 1, 1],
            [2**53 + 3, 1],
            [1, -(2**1076)],
            [2**1024 - 2**970 - 1, 1],
            [2**1024 - 2**970, 1],
        ]
        for _ in range(60):
            pairs.append(
                [rng.choice([-1, 1]) * rng.getrandbits(rng.randrange(1, 1200)) for _ in range(2)]
            )

        def div(x, y):
            return x / y

        with tempfile.TemporaryDirectory() as d:
            p = Path(d) / "Division.lean"
            p.write_text(
                HEADER + Compiler(m, m.body[0]).generate("rat") + evaluations("rat", pairs)
            )
            out = lean(p)
            actual = dict(s.split(" ", 1) for s in out.splitlines() if s.startswith("@"))
            for j, args in enumerate(pairs):
                self.assertEqual(python_call(div, args), actual[f"@rat.{j}"])

    def test_recursion_and_fuel(self):
        source = """def f(x):
    while x > 0:
        x -= 1
    return x
"""
        m = ast.parse(source)
        with tempfile.TemporaryDirectory() as d:
            p = Path(d) / "Fuel.lean"
            p.write_text(
                HEADER
                + Compiler(m, m.body[0], limit=2).generate("t")
                + evaluations("t", [[2], [3]])
            )
            out = lean(p)
            self.assertIn("@t.0 i0|i2", out)
            self.assertIn("@t.1 error !iteration|i3", out)
