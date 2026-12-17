"""Source validation, Python agreement and rejection of a wrong loop bound."""

from math import factorial
import subprocess
import unittest

from pythonlean.loopcert import HEADER, OUTPUT, demo, emit, original


class LoopCertificates(unittest.TestCase):
    def test_reproduce(self):
        self.assertEqual(demo(), OUTPUT.read_text())

    def test_changed_bound_does_not_pass(self):
        text = """def f(n: int) -> int:
    s = 0
    for i in range(1, n):
        s += i
    return s"""
        result = subprocess.run(
            ["lake", "env", "lean", "--stdin"],
            text=True,
            capture_output=True,
            timeout=90,
            input=HEADER + emit(text) + "\nend PyLean.Text.Fold\n",
        )
        self.assertNotEqual(result.returncode, 0)
        self.assertIn("rfl", result.stdout)
        self.assertNotIn("maximum", result.stdout)

    def test_value_or_exception(self):
        ns = {"__builtins__": {}, "int": int, "ValueError": ValueError, "range": range}
        exec(original(), ns)
        program = ["import PyLean.FoldExamples", "open PyLean.Text.Fold"]
        program.append("""def showResult (n : Int) : String :=
  match compiled treeDef n with
  | .ok x => toString x
  | .error e => e""")
        expected = []
        for n in [*range(-10, 101), 300, 512]:
            try:
                v = ns["factorial"](n)
                self.assertEqual(v, factorial(n))
            except ValueError:
                self.assertLess(n, 0)
                v = "ValueError"
            expected.append(str(v))
            program.append(f"#eval IO.println (showResult ({n}))")
        result = subprocess.run(
            ["lake", "env", "lean", "--stdin"],
            text=True,
            capture_output=True,
            input="\n".join(program) + "\n",
            timeout=90,
        )
        self.assertEqual(result.returncode, 0, result.stdout[:200])
        self.assertEqual(result.stdout.splitlines(), expected)
