import ast
from pathlib import Path
from tempfile import TemporaryDirectory
import unittest

from pythonlean.compiler import select, Unsupported
from pythonlean.extended import Extended, compile_file
from pythonlean.effect_checks import inputs
from pythonlean.transfer import load_definition, observe


class ExtendedTests(unittest.TestCase):
    def compile(self, src):
        m = ast.parse(src)
        f = select(m, "probe")
        c = Extended(m, f)
        src = c.generate("pl")
        return src, load_definition(m, f, c)

    def test_observable_handler_local(self):
        with self.assertRaises(Unsupported):
            self.compile("""def probe(x):
    try:
        msg = f"{x}"
        raise ValueError(msg)
    except ValueError:
        return msg""")

    def test_reject(self):
        for expr in (
            "isinstance(range(2),list)",
            "(x, x)",
            "[[x]]",
            "eval(x)",
            "x()",
            "divmod(x, 2)",
        ):
            with self.subTest(expr=expr), self.assertRaises(Unsupported):
                self.compile("def probe(x): return " + expr)

    def test_no_incomplete_calls(self):
        with self.assertRaises(Unsupported):
            self.compile("def helper(x,y=2): return x+y\ndef probe(x): return helper(x)")

    def test_no_eager_reversed_with_mutation(self):
        with self.assertRaises(Unsupported):
            self.compile("def probe(x):\n    for i in reversed(x): x[0]=7\n    return x")

    def test_descriptors_not_modeled(self):
        with TemporaryDirectory() as tmp:
            p = Path(tmp) / "t.py"
            p.write_text("class A(B):\n    def tick(self): return self.n")
            with self.assertRaises(Unsupported):
                compile_file(p, "A.tick")

    def test_helpers(self):
        src, fn = self.compile(
            "def f(x): return x\ndef g(x): return f(x)\ndef probe(x): return g(x)+f(x)"
        )
        self.assertIn("plD0D0_preserves", src)
        self.assertIn("plD1_preserves", src)
        self.assertEqual(fn(2), 4)

    def test_alias_encoding(self):
        x = []
        self.assertEqual(inputs([5, x, x, []]), "[.i (5), .vec [], .ref 0, .vec []]")
        _, fn = self.compile("def probe(x,y):\n    x+=[7]\n    return y")
        self.assertEqual(observe(fn, [x, x]), "[7]|[7]|[7]")
        self.assertEqual(x, [])
