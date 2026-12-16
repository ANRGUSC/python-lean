from copy import deepcopy
from pathlib import Path
import tempfile
import unittest

from pythonlean.check import evaluate, explore, lean_process
from pythonlean.instances import Case, ROUNDING


class Comparison(unittest.TestCase):
    def test_gap_and_tie(self):
        with lean_process() as lean:
            for profile, start in [(0, 0), (1, 1), (2, 0), (3, 3), (4, 1)]:
                rec = evaluate(Case((1, 1), (profile, profile), 3), lean)
                choice = rec["python"]["choice"]
                self.assertTrue(rec["tie"])
                self.assertEqual(choice["node"], rec["input"]["rows"][0]["node"])
                self.assertEqual(choice["start"], start)
                self.assertEqual(rec["python"], rec["lean"])

    def test_counterexample_in_both_orders(self):
        with lean_process() as lean:
            orders = set()
            for mask in (1, 2):
                rec = evaluate(Case((1, 1), (0, 0), mask, cost=1), lean)
                orders.add(rec["input"]["rows"][0]["allowed"])
                self.assertEqual(rec["python"]["exception"], "ConstraintViolation")
                self.assertEqual(rec["python"], rec["lean"])
                self.assertEqual(rec["feasible_min"]["stop"], 1)
            self.assertEqual(orders, {True, False})

    def test_inexact_roundtrip(self):
        with lean_process() as lean:
            rec = evaluate(ROUNDING, lean)
            self.assertEqual(rec["python"]["choice"]["start"], ROUNDING.now - 1)
            self.assertEqual(rec["lean"]["choice"]["start"], ROUNDING.now)
            self.assertEqual(rec["lean"]["choice"]["stop"], ROUNDING.now + 1)

    def test_negative_controls_save_and_replay(self):
        # Perturb just one observable at a time after executing real Lean.
        # Stateright must find exactly that mismatch and replay the transition.
        with lean_process() as lean, tempfile.TemporaryDirectory() as tmp:
            for field in ("choice", "exception", "schedule"):

                def mutant(inp, field=field):
                    answer = deepcopy(lean(inp))
                    answer[field] = {"choice": None, "exception": "ValueError", "schedule": []}[
                        field
                    ]
                    return answer

                out = Path(tmp) / field
                result = explore([Case((1,), (0,), 1)], mutant, out, {field})
                self.assertEqual(result["verdicts"][field], "Violated")
                self.assertTrue((out / (field + ".json")).exists())
