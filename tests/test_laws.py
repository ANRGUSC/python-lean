"""Reject a hypothesis that beats interpolation and all finite challenges."""

import subprocess
import unittest

from pythonlean.laws import HEADER, fit, infer, shift


class Polynomial(unittest.TestCase):
    def test_cubic_interactions(self):
        def p(args):
            x, y = args
            return 2 * x * x * y - x + 4

        self.assertEqual(fit(2, p), {(): 4, (0,): -1, (0, 0, 1): 2})
        self.assertEqual(dict(shift({(0, 0): 1}, 1)), {(0, 1): 2, (1, 1): 1})
        with self.assertRaisesRegex(ValueError, "refuted"):
            fit(2, p, 2)

    def test_no_execution(self):
        with self.assertRaises(ValueError):
            infer("subject", "def f(x: int) -> int:\n    return unknown(x)")

    def test_kernel_rejects_overfit(self):
        # This polynomial vanishes at the training point and at every
        # additional challenge for a one-variable constant fit.
        malicious = "x*(x+1)*(x-2)*(x-5)*(x+5)*(x+2)*(x-1)"
        for expr, degree, good in (("3*(x-1)*(x+2)", 2, True), (malicious, 0, False)):
            src = "def f(x: int) -> int:\n    return " + expr
            proposal = infer("subject", src, degree)
            if not good:
                self.assertIn("semantics subjectSrc [x0] = some (.ok (0))", proposal)
            result = subprocess.run(
                ["lake", "env", "lean", "--stdin"],
                input=HEADER + proposal + "\nend PyLean.Text\n",
                text=True,
                capture_output=True,
                timeout=90,
            )
            self.assertEqual(result.returncode == 0, good, result.stdout + result.stderr)
            if not good:
                self.assertIn("grind", result.stdout)
                self.assertNotIn("maximum", result.stdout)
                self.assertNotIn("sorry", result.stdout)
