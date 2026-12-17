"""Negative controls for the whole-graph comparator. No optional solver required."""

from copy import deepcopy
from dataclasses import replace
import json
import unittest

from pythonlean.dags import ART, Job, grid, ideal, optimum, payload, shapes, violations
from pythonlean.dags_suite import cases


class Schedules(unittest.TestCase):
    def test_domain(self):
        self.assertEqual(len(list(shapes())), 13)
        self.assertEqual(len(set(grid())), 1094)
        self.assertEqual(len(set(cases())), 104)
        self.assertEqual(sum(0 in j.masks for j in grid()), 156)
        self.assertEqual(sum(all(x == 3 for x in j.masks) for j in grid()), 157)

    def test_replay_uses_data_not_answers(self):
        j = Job((2, 4), ((0, 1, 3),), masks=(1, 2))
        data = payload(j, [1, 0], [0, 1], True)
        self.assertNotIn("order", data)
        self.assertNotIn("choice", data)
        self.assertEqual(data["weight"], [9, 18])
        self.assertEqual(data["comm"][0][1], 6)
        self.assertEqual(data["delay"][0][1], [[0, 3], [3, 0]])
        actual, _ = ideal(j, [1, 0], [0, 1])
        self.assertEqual(actual["schedule"][0]["tasks"], [dict(task=1, start=5, stop=7)])
        self.assertEqual(optimum(j), 7)
        self.assertEqual(violations(j, actual["schedule"]), [])
        self.assertIn(
            "prefix", violations(replace(j, prefix=True, speed=(2, 2)), actual["schedule"])
        )
        with self.assertRaises(ValueError):
            payload(replace(j, cost=(1, 4)), [1, 0], [0, 1], True)

    def test_detect_each_bad_observation(self):
        j = Job((2, 4), ((0, 1, 3),), masks=(1, 2))
        ref, _ = ideal(j, [0, 1], [0, 1])
        original = ref["schedule"]
        self.assertEqual(violations(j, original), [])
        for field, change in [
            ("missing", lambda a, b: b.clear()),
            ("duplicate", lambda a, b: b.extend(a)),
            ("eligibility", lambda a, b: a.append(b.pop())),
            ("duration", lambda a, b: b[0].update(stop=8)),
            ("precedence", lambda a, b: b[0].update(start=4, stop=6)),
            ("release", lambda a, b: a[0].update(start=-1, stop=1)),
            ("overlap", lambda a, b: a.append(dict(task=1, start=1, stop=5))),
        ]:
            copy = deepcopy(original)
            change(*(r["tasks"] for r in copy))
            self.assertIn(field, violations(j, copy))

    def test_specific_insertion_cases(self):
        for j in list(grid())[-2:]:
            result, insertions = ideal(j, [0, 1], list(range(len(j.cost))))
            self.assertEqual(insertions, 1)
            self.assertEqual(violations(j, result["schedule"]), [])

    def test_local_does_not_imply_global(self):
        j = Job((2, 2, 10, 2), ((0, 1, 3), (0, 2, 3), (1, 3, 3), (2, 3, 3)))
        for nodes in [[1, 0], [0, 1]]:
            ref, _ = ideal(j, nodes, [0, 1, 2, 3])
            self.assertEqual(ref["order"], [0, 2, 1, 3])
            self.assertEqual(violations(j, ref["schedule"]), [])
            self.assertEqual(max(t["stop"] for r in ref["schedule"] for t in r["tasks"]), 10)
        self.assertEqual(optimum(j), 8)

    def test_preserved_lookahead_failure(self):
        record = json.loads((ART / "lookahead.json").read_text())
        job = Job(**record["job"])
        self.assertEqual(violations(job, record["result"]), [])
        costs = {}
        for item in record["forecasts"]:
            forecast = item["prediction"]
            self.assertEqual(violations(job, forecast), [])
            row = next(r for r in forecast if r["node"] == item["node"])
            self.assertIn(item["task"], [t["task"] for t in row["tasks"]])
            self.assertEqual(max(t["stop"] for r in forecast for t in r["tasks"]), item["makespan"])
            if item["task"] == 0:
                costs[item["node"]] = item["makespan"]
        self.assertEqual(len(costs), 2)
        self.assertEqual(min(costs.values()), optimum(job))
        self.assertGreater(costs[record["chosen_source_node"]], min(costs.values()))

    def test_nested_coverage(self):
        rows = json.loads((ART / "nested.json").read_text())
        main = json.loads((ART / "suite.json").read_text())["schedulers"]
        tested = [*main, *rows["deterministic"], *rows["stochastic"]]
        self.assertCountEqual(rows["inventory"].keys(), tested)
        self.assertEqual(len(tested), 39)
        self.assertEqual(sum(v["counts"]["calls"] for v in rows["deterministic"].values()), 1040)
        for outcomes in rows["stochastic"].values():
            for profile in ("default", "finite"):
                values = outcomes[profile]
                self.assertEqual(
                    sum(v for k, v in values.items() if k != "with_runtime_warning"), 52
                )

    def test_local_link_control(self):
        j = Job((2, 2), ((0, 1, 3),))
        self.assertEqual(optimum(j), 2)
        self.assertEqual(optimum(replace(j, finite_local=True)), 5)
        with self.assertRaises(ValueError):
            payload(replace(j, finite_local=True), [1, 0], [0, 1], True)
