import ast
import unittest
from pathlib import Path
from tempfile import TemporaryDirectory
from unittest.mock import patch

from pythonlean.compet_audit import eligible, index
from pythonlean.compet_contracts import classify, definition
from pythonlean.competitors import Fn, IsolateError, Translator, arg, isolated, lean_batch, probes


class ControlTests(unittest.TestCase):
    def test_no_implicit_numeric_conversion(self):
        self.assertRaises(IsolateError, arg, 2, "float")
        self.assertRaises(IsolateError, arg, True, "int")
        self.assertRaises(IsolateError, arg, [True], ("list", "int"))
        self.assertIn("9223372036854775808", arg(-0.0, "float"))

    def test_definition_isolated_preserving_decorators(self):
        src = "a = 1\n@wrap\ndef f(x): return x\ny=2\n"
        fn = ast.parse(src).body[1]
        self.assertEqual(definition({"source": src}, fn), "@wrap\ndef f(x): return x\n")

    def test_reject_ambient_actions(self):
        with TemporaryDirectory() as td:
            for src in (
                "def f(x=foo()): pass",
                "@other\ndef f(): pass",
                "def f(x: make()): pass",
                'def f(x:"factory()"): pass',
                "def f(): pass\ny=1",
            ):
                self.assertRaises(IsolateError, isolated, src, Path(td) / "temp.py")

    def test_leanfran_negative_control(self):
        with TemporaryDirectory() as td:
            body = "def square(x: int) -> int:\n    return x * x"
            f = Fn(isolated(body, Path(td) / "square.py"), "d0001")
            code = Translator([f]).definition(f)
            tests, expected = probes(f, [[2], [3.1]])
            self.assertEqual(expected, {"d0001.0": "i4"})
            record = {}
            with patch("pythonlean.competitors.subprocess.run") as execute:
                execute.return_value.returncode = 0
                execute.return_value.stdout = "@d0001.0 i5"
                execute.return_value.stderr = ""
                lean_batch([(record, code, tests, expected)], Path(td) / "test.lean")
            self.assertEqual(record["status"], "elaborated")
            self.assertEqual(record["matched"], 0)
            self.assertIn("d0001.0", record["differences"])

    def test_eligible_probe_accounting(self):
        from hashlib import sha256

        with TemporaryDirectory() as td:
            src = "def square(x: int) -> int:\n    return x * x\n"
            f = Fn(isolated(src, Path(td) / "square.py"), "d0001")
            code = Translator([f]).definition(f)
            inputs = {"id": "d0001", "source": src, "calls": [[2], [2.5], [8]]}
            info = dict(
                status="elaborated",
                sha256=sha256(code.encode()).hexdigest(),
                typed=2,
                matched=1,
                differences={"d0001.2": ["i64", "i128"]},
            )
            fn = ast.parse(src).body[0]
            self.assertEqual(eligible(inputs, fn, info, Path(td)), {"d0001.0", "d0001.2"})
            info["typed"] = 1
            self.assertRaises(ValueError, eligible, inputs, fn, info, Path(td))
            info["typed"] = 2
            info["replay"] = "Lean error"
            self.assertEqual(eligible(inputs, fn, info, Path(td)), set())

    def test_overlap_requires_the_same_panel(self):
        self.assertRaises(ValueError, index, [{"id": "a"}, {"id": "a"}], ["a"])
        self.assertRaises(ValueError, index, [{"id": "a"}], ["b"])
        self.assertEqual(index([{"id": "a"}], ["a"]), {"a": {"id": "a"}})

    def test_verification_success_needs_exit_and_verdict(self):
        self.assertEqual(classify("nagini", 1, "Verification successful"), "tool error")
        self.assertEqual(classify("nagini", 0, ""), "tool error")
        self.assertEqual(classify("nagini", None, "Verification successful"), "timeout")
        self.assertEqual(classify("nagini", 0, "Verification successful"), "verified")
        self.assertEqual(classify("esbmc", 0, "VERIFICATION SUCCESSFUL"), "bounded success")
