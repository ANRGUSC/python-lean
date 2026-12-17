"""Reject source substitutions, duplicates and incorrect success counts."""

import gzip
import json
import unittest

from pythonlean.blind_report import ARCHIVE, merge


class PairedReports(unittest.TestCase):
    def setUp(self):
        self.parts = json.loads(gzip.decompress((ARCHIVE / "workers.json.gz").read_bytes()))

    def test_population(self):
        with self.assertRaisesRegex(ValueError, "denominator"):
            data = self.parts["packages-all"]["rows"]
            data[-1]["id"] = data[0]["id"]
            merge(self.parts)

    def test_source(self):
        self.parts["py2lean-2"]["rows"][0]["digest"] = "different"
        with self.assertRaisesRegex(ValueError, "source mismatch"):
            merge(self.parts)

    def test_success_claim(self):
        self.parts["current-all"]["counts"]["elaborated"] += 1
        with self.assertRaisesRegex(ValueError, "bad report"):
            merge(self.parts)
