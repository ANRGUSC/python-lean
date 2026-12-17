import ast
from pathlib import Path
import tempfile
import unittest
from pythonlean.packages import HEADER, Packages
from pythonlean.compiler import val, ls
from pythonlean.transfer import check_batch, observe


class PackagesTest(unittest.TestCase):
    def test_calls(self):
        examples = [
            (
                "s, /",
                'return f\'{s.removeprefix("~").removesuffix(".txt")}!\'',
                ["~α.txt", ".txt", ""],
            ),
            (
                "s",
                "return s.startswith(('x', 'abc')) or s.endswith(('Q','!'))",
                ["abc", "x", "Q", "a!", ""],
            ),
            ("s", "return s.replace('', 'x')", ["", "ab", "✓"]),
            ("s", "return s.isascii()", ["", "ab", "✓"]),
            ("d", "return d.get('x')", [{}, {"x": 42}]),
            ("x", "a = b = [x]\n    b.append(x)\n    return len(a)", [2, -3]),
            (
                "x",
                """try:
        y = 4 // x
        if x == 1:
            raise ValueError
    except ZeroDivisionError:
        raise ValueError
    except ValueError:
        return -1
    else:
        return y""",
                [0, 1, 2, -2],
            ),
        ]
        goals, codes, expected = [], [], {}
        for i, (arg, body, values) in enumerate(examples):
            src = f"def subject({arg}):\n    {body}"
            tree = ast.parse(src)
            key = f"pkg{i}"
            goals.append(key)
            codes.append(Packages(tree, tree.body[0]).generate(key))
            env = {}
            exec(src, env)
            for j, x in enumerate(values):
                k = f"{key}.{j}"
                expected[k] = observe(env["subject"], [x])
                codes.append(
                    f'#eval IO.println ("@{k} " ++ displayE (target {key} 128 {ls([val(x)])}))\n'
                )
        with tempfile.TemporaryDirectory() as tmp:
            got, _ = check_batch(codes, HEADER, Path(tmp) / "Check.lean", goals)
        self.assertEqual(got, expected)
