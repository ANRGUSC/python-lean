"""Integrity checks on published outcomes, independent of tool installation."""

from collections import Counter
from hashlib import sha256
import json
from pathlib import Path
import unittest

ROOT = Path(__file__).resolve().parents[1]
BASE = ROOT / "artifacts/competitors"
HOST = BASE / "actions"
SIZES = {"dev": 800, "eval": 200, "humaneval": 164}


def read(path):
    return json.loads(path.read_text())


class PublishedEvidence(unittest.TestCase):
    def test_locked_inputs(self):
        for line in (BASE / "frozen.sha256").read_text().splitlines():
            digest, name = line.split()
            self.assertEqual(sha256((ROOT / name).read_bytes()).hexdigest(), digest)

    def test_archives_and_rows(self):
        files = set()
        for archive in read(HOST / "provenance.json").values():
            for name, expected in archive["files"].items():
                self.assertNotIn(name, files)
                files.add(name)
                self.assertEqual(sha256((HOST / name).read_bytes()).hexdigest(), expected)
                report = read(HOST / name)
                rows = report["rows"]
                self.assertEqual(len(set(r["id"] for r in rows)), len(rows))
                self.assertEqual(Counter(r["status"] for r in rows), report["counts"])
                if report["method"] in ("leanfran", "pasta"):
                    self.assertEqual(rows, read(BASE / name)["rows"])
                if report["method"] in ("nagini", "esbmc"):
                    self.assertEqual(
                        [(r["id"], r["sha256"]) for r in rows],
                        [(r["id"], r["sha256"]) for r in read(BASE / name)["rows"]],
                    )
        self.assertEqual(
            files, {p.name for p in HOST.glob("*.json") if p.name != "provenance.json"}
        )

    def test_whole_denominator_and_shared_sample(self):
        for split, size in SIZES.items():
            keys = [split[0] + f"{i:04d}" for i in range(size)]
            for method in ("pasta", "leanfran", "py2lean"):
                report = read(HOST / f"{method}-{split}.json")
                self.assertEqual([r["id"] for r in report["rows"]], keys)
                if method == "py2lean":
                    for r in report["rows"]:
                        self.assertEqual("sha256" in r, r["status"] in {"Lean error", "elaborated"})
                else:
                    self.assertEqual(sum(r["cases"] for r in report["rows"]), report["cases"])
            arms = []
            for method in ("nagini", "esbmc"):
                report = read(HOST / f"{method}-{split}.json")
                arms.append({r["id"]: r["sha256"] for r in report["rows"]})
            self.assertEqual(arms[0], arms[1])
            self.assertEqual(len(arms[0]), 3 if split == "humaneval" else 12)
            self.assertLessEqual(arms[0].keys(), set(keys))

    def test_independent_control_verdicts(self):
        gcd = read(HOST / "esbmc-gcd.json")["rows"][0]
        self.assertEqual(gcd["property"], "uncaught exception: ZeroDivisionError")
        self.assertEqual(gcd["sha256"], read(HOST / "nagini-gcd.json")["rows"][0]["sha256"])
        contracts = read(HOST / "nagini-contracts.json")["rows"]
        status = {r["id"]: r["status"] for r in contracts}
        self.assertEqual(status["p056_contract"], "verified")
        self.assertEqual(status["p056_mutant"], "unproved")

    def test_paired_evidence(self):
        for arm in ("legacy", "extended"):
            joined = read(BASE / f"overlap-{arm}.json")
            self.assertEqual({r["split"] for r in joined}, set(SIZES))
            for record in joined:
                split = record["split"]
                ctrl = read(HOST / f"leanfran-{split}.json")
                subjects = read(ROOT / f"artifacts/transfer/{arm}-{split}.json")
                counts = Counter(record["declarations"])
                self.assertEqual(sum(counts.values()), SIZES[split])
                self.assertEqual(
                    counts["both"] + counts["leanfran_only"], ctrl["counts"]["elaborated"]
                )
                self.assertEqual(
                    counts["both"] + counts["transfer_only"], subjects["metrics"]["certified"]
                )
                self.assertEqual(ctrl["cases"], subjects["metrics"]["calls"])
                self.assertLessEqual(len(record["common_probes"]), ctrl["typed"])
