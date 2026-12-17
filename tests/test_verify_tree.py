import json
from pathlib import Path
import tempfile
import unittest

from pythonlean.verify import run
from pythonlean.paircert import find


class TreeTests(unittest.TestCase):
    def test_inventory(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            tree = root / "repo"
            tree.mkdir()
            (tree / "test.py").write_text(
                "raise RuntimeError('module must never run')\n"
                "def square(x: int) -> int:\n    return x * x\n"
                "async def pending():\n    pass\n"
                "class C:\n    def x(self):\n        return self.a\n"
            )
            (tree / "broken.py").write_text("def malformed")
            out = root / "evidence"
            report = run(tree, out)
            self.assertEqual(json.loads((out / "report.json").read_text()), report)
            self.assertEqual([r["function"] for r in report["rows"]], ["square", "pending", "x"])
            self.assertEqual(report["definitions"], 3)
            self.assertEqual(report["source_checked"], 1)
            self.assertEqual(report["command_checked"], 2)
            self.assertEqual(report["rows"][0]["exact"]["route"], "polynomial")
            self.assertEqual(len(report["unreadable"]), 1)
            with self.assertRaises(FileExistsError):
                run(tree, out)

    def test_inference(self):
        self.assertEqual(find([1, 0, 1, 2, 9, 44, 265, 1854, 14833]), (1, 1, 1, 1))
        self.assertEqual(find([0, 1, 1, 2, 3, 5, 8, 13, 21, 34]), (0, 1, 0, 1))
