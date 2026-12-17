"""Independent fixtures for the CEGIS loop and its fail-closed cases."""

from itertools import product
import unittest

from pythonlean.synth import fit, replay, summary


class Synthesis(unittest.TestCase):
    def test_affine_misses_interactions(self):
        data = [((a, b), 3 + a * b) for a, b in product(range(2), repeat=2)]
        affine = fit(["a", "b"], data, 1)
        self.assertIsNone(affine["expression"])
        self.assertEqual(affine["history"][-1]["status"], "inconsistent")
        full = fit(["a", "b"], data)
        self.assertEqual(full["expression"], "(3) + a * b")
        self.assertEqual(summary({"f": {"fits": {"base": full}}})["affine_only"], 0)

    def test_replay_returns_a_real_witness(self):
        self.assertEqual(replay([True, True, False]), 2)
        self.assertIsNone(replay([True] * 3))

    def test_inconsistent_examples_never_become_terms(self):
        self.assertIsNone(fit(["x"], [((1,), 0), ((1,), 1)])["expression"])

    def test_unseen_polynomial_and_search_limits(self):
        rows = [(pair, 2 + 3 * pair[0] - pair[1]) for pair in product(range(3), repeat=2)]
        fit_result = fit(["a", "b"], rows)
        self.assertEqual(fit_result["degree"], 1)
        self.assertEqual(fit_result["expression"], "(2) + (3) * a + (-1) * b")
        self.assertIsNone(fit([], [((), 9)])["expression"])
