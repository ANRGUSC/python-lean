"""Guard transformations, especially where overgeneralization changes the result."""

import ast
import json
import unittest

from pythonlean.compiler import select
from pythonlean.refine import Refined, encode_nested, character_views
from pythonlean.transfer import ARCHIVE


def program(expr):
    m = ast.parse("def check(x):\n    return " + expr)
    return Refined(m, select(m, "check")).generate("compiled")


class RefinementTests(unittest.TestCase):
    def test_lazy_divisor_sum(self):
        source = program("sum(k for k in range(1, x) if x % k == 0)")
        self.assertIn("reduceRange", source)
        self.assertIn("remainderFilter", source)

    def test_do_not_hoist_bound_names(self):
        for expr in (
            "sum(k for k in range(x) if k % k == 0)",
            "sum(k for k in range(x) if x % k == k)",
            "sum(x for k in range(x) if x % k == 0)",
            "sum(k for k in range(x) if x % k == 0 if k > 1)",
        ):
            with self.subTest(expr=expr):
                self.assertNotIn("reduceRange", program(expr))

    def test_no_character_list_escape(self):
        for use in (
            "return y",
            "return y[:2]",
            "y.append(x)",
            "return isinstance(y, list)",
            "return y == x",
        ):
            m = ast.parse("def f(x):\n    y=list(str(x))\n    " + use)
            self.assertEqual(list(character_views(m.body[0])), [])

    def test_float_elements_bitwise(self):
        self.assertEqual(encode_nested([1, -0.0, "A"]), "m[i1,f9223372036854775808,s[65]]")
        self.assertNotEqual(encode_nested([1, -0.0]), encode_nested([1, 0.0]))

    def test_supplement(self):
        data = json.loads((ARCHIVE.parent / "supplement.json").read_text())
        rows = list(data["observations"].values())
        self.assertEqual(sum(r["extra"] for r in rows), 26)
        self.assertEqual(len(rows), 70)
        self.assertEqual(sum(r["expected"] != r["before"] for r in rows), 4)
        self.assertTrue(all(r["after"] == r["expected"] for r in rows))

    def test_preserve_all_failed_examples(self):
        original = set()
        for split in ("dev", "eval", "humaneval"):
            prior = json.loads((ARCHIVE / ("extended-" + split + ".json")).read_text())
            original.update(w["probe"] for w in prior["witnesses"])
        last = set()
        for name in ("first-refinement", "compensated", "cells", "refinement", "sweep"):
            row = json.loads((ARCHIVE.parent / (name + ".json")).read_text())
            fixed = set(row["repaired"])
            remaining = {w[0] for w in row["remaining"]}
            self.assertEqual(original, fixed | remaining)
            self.assertFalse(fixed & remaining)
            self.assertTrue(last <= fixed)
            self.assertFalse(row["directed_errors"])
            self.assertFalse(row["regressed"])
            last = fixed
