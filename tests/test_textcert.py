"""Mutation and input-selection tests for the independent exact-text route."""

import unittest

from pythonlean.textcert import OUTPUT, emit, extract, fixtures, generate


class Source(unittest.TestCase):
    def test_frozen(self):
        pairs = list(fixtures())
        self.assertEqual(
            [k for k, _ in pairs], ["finish", "slack", "square_distance", "p036", "p056"]
        )
        self.assertEqual(generate(pairs), OUTPUT.read_text())

    def test_no_execution(self):
        with self.assertRaises(ValueError):
            emit("candidate", "def f(n: int) -> int:\n    return side_effect(n)")
        with self.assertRaises(ValueError):
            extract("@decorator\ndef f(n: int) -> int:\n    return n", "f")

    def test_complete_extraction(self):
        text = "def f(n: int) -> int:\n    return n * n"
        self.assertEqual(extract("\n\n" + text + "\n", "f"), text)
        self.assertNotEqual(emit("foo", text), emit("foo", text.replace("*", "+")))
        self.assertIn("parse fooSrc = some fooDef", emit("foo", text))

    def test_witness_is_untrusted(self):
        # Formatting unsupported by the Lean grammar may still give an AST.
        # The proof *must* include the original string and a parsing obligation.
        text = "def f(n: int=7) -> int:\n    return n"
        evidence = emit("foo", text)
        self.assertIn("int=7", evidence)
        self.assertIn("foo_parse : parse fooSrc = some fooDef := by rfl", evidence)
