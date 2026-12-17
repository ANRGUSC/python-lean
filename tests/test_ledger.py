from pathlib import Path
import subprocess
import tempfile
import unittest
from pythonlean.ledger import render, number


class LedgerTest(unittest.TestCase):
    def test_strict(self):
        for value in (-1, 1.001, True, float("nan")):
            with self.assertRaises((ValueError, OverflowError)):
                number(value)

    def test_faults(self):
        j = dict(
            cost=[2, 2],
            speed=[1, 2],
            edges=[[0, 1, 3]],
            masks=[1, 3],
            now=0,
            prefix=False,
            finite_local=False,
        )
        one = dict(task=0, start=0, stop=2)
        two = dict(task=1, start=5, stop=6)
        cases = [
            ([one], [two], True),
            ([one], [], False),
            ([one], [dict(two, start=4, stop=5)], False),
            ([one], [dict(two, stop=7)], False),
            ([one, dict(two, start=1, stop=3)], [], False),
            ([], [dict(one, stop=1), two], False),
            ([one, one], [two], False),
        ]
        lines = ["import PyLean.Ledger", "open PyLean.Ledger"]
        for a, b, ok in cases:
            problem, entries = render(j, [dict(node=0, tasks=a), dict(node=1, tasks=b)])
            lines.append(f"example : check {problem} {entries} = {str(ok).lower()} := by rfl")
        with tempfile.TemporaryDirectory() as tmp:
            file = Path(tmp) / "Faults.lean"
            file.write_text("\n".join(lines))
            subprocess.run(["lake", "env", "lean", str(file)], check=True)
