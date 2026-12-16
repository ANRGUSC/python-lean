import ast
from pathlib import Path
import subprocess
import tempfile
import unittest

from pythonlean import pure
from pythonlean.generate import extract
from pythonlean.sources import SAGA, check_source
from pythonlean.instances import HeftScheduler
from leanfran.translate import Fn, TranslateError


class SourceValidation(unittest.TestCase):
    def test_rejects_unsupported(self):
        for source in [
            "def f(a: int) -> int: return a / 2",
            "def f(a: int) -> int: return True",
            "def f(a: int) -> int: return a + b",
            "def f(a: int) -> int: return a.bit_length()",
            "def f(a: int = 0) -> int: return a",
            "def f(a: int) -> int: return a if a else 0",
            "def f(a: int) -> int: a += 1; return a",
            "def f(a: float) -> int: return 3",
            "@decorator\ndef f(a: int) -> int: return a",
            "print('unsupported')",
        ]:
            with self.subTest(source), self.assertRaises(pure.Unsupported):
                pure.validate(ast.parse(source))

    def test_new_function_and_negative_proof(self):
        with tempfile.TemporaryDirectory() as directory:
            path = Path(directory) / "polynomial.py"
            path.write_text("def energy(x: int, y: int) -> int:\n    return x * x + y * 2\n")
            generated = pure.generate(path)
            self.assertIn("energy_preserves", generated)
            for corrupt in (False, True):
                code = generated.replace("(.add ", "(.sub ") if corrupt else generated
                check = subprocess.run(
                    ["lake", "env", "lean", "--stdin"], text=True, input=code, capture_output=True
                )
                self.assertEqual(check.returncode == 0, not corrupt, check.stdout + check.stderr)
                if corrupt:
                    self.assertIn("rfl", check.stdout)

    def test_source_lock_rejects_drift(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            path = root / "saga/schedulers/heft.py"
            path.parent.mkdir(parents=True)
            path.write_text("pass\n")
            with self.assertRaisesRegex(ValueError, "Unreviewed"):
                check_source(root)

    def test_strict_tie_rule(self):
        text = (SAGA / "saga/schedulers/heft.py").read_text()
        changed = text.replace("finish_time < min_finish_time", "finish_time <= min_finish_time")
        with self.assertRaisesRegex(pure.Unsupported, "strict"):
            extract(changed, (SAGA / "saga/__init__.py").read_text())

    def test_leanfran_direct_method_limit(self):
        with self.assertRaisesRegex(TranslateError, "self.*no type annotation"):
            Fn(HeftScheduler.schedule, "schedule")
