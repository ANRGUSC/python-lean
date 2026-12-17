"""Check that both workers received the same mathematical goals and original bodies."""

from hashlib import sha256
import json
import unittest

from pythonlean.paired_laws import (
    ARCHIVE,
    SPEC,
    lean,
    nagini,
    tasks,
    validate_python,
    verdicts,
)


class Matched(unittest.TestCase):
    def test_originals_and_mutants(self):
        data = json.loads(ARCHIVE.read_text())
        local = json.loads(ARCHIVE.with_name("paired-local.json").read_text())
        self.assertEqual(verdicts(data), verdicts(local))
        balanced = json.loads(ARCHIVE.with_name("paired-balanced.json").read_text())
        self.assertEqual(verdicts(data), verdicts(balanced))
        self.assertEqual(balanced["cpu_count"], 2)
        self.assertEqual(balanced["sampled_rss_limit_mib"], 2048)
        self.assertEqual(data["budget_seconds"], 30)
        by_key = {(r["name"], r["mutant"], r["method"]): r for r in data["runs"]}
        self.assertEqual(len(by_key), 16)
        n = 0
        for name, src in tasks():
            count = validate_python(src, SPEC[name])
            n += count
            for mutant in (False, True):
                expr = SPEC[name].replace("z", "(z + 1)") if mutant else SPEC[name]
                for method, gen in (("lean", lean), ("nagini", nagini)):
                    r = by_key.pop((name, mutant, method))
                    self.assertEqual(r["source"], sha256(src.encode()).hexdigest())
                    self.assertEqual(r["spec"], expr)
                    self.assertEqual(r["observations"], count)
                    self.assertEqual(r["input"], sha256(gen(src, expr).encode()).hexdigest())
                    self.assertEqual(r["status"], "unproved" if mutant else "verified")
        self.assertFalse(by_key)
        self.assertEqual(n, 640)
