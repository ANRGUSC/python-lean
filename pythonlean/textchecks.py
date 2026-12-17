"""Differential tests of fixed generated probes for the Lean text front end."""

import itertools
import json
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory

from . import ROOT

PROBES = [
    "x - y - 1",
    "(x - y) * (x + y)",
    "x + 2 * y",
    "x // y",
    "x % y",
    "-x // -y",
    "-(x - y) * 2",
    "x * -y + 3",
    "x // y if y else 3",
    "x if y else 1 // y",
    "x // 2 * y % 3",
    "x * y // 7 + x % -3",
]


def cases():
    for expr in PROBES:
        src = f"def f(x: int, y: int) -> int:\n    return {expr}"
        # Only constant arithmetic probes in this file reach exec.
        scope = {}
        exec(src, scope)
        yield src, scope["f"]


def main():
    lean = """import PyLean.TextParse
open PyLean.Text
def report (src : String) : IO Unit := do
  let some f := translate src | throw (IO.userError "rejected probe")
  for x in List.range 9 do
    for y in List.range 9 do
      let args : List Int := [(x : Int)-4,(y : Int)-4]
      let value := match f args with
        | .ok (.i v) => toString v
        | .error e => e
        | _ => "unexpected"
      IO.println ("PROBE " ++ value)
"""
    expected = []
    for src, fn in cases():
        lean += f"#eval report {json.dumps(src)}\n"
        for x, y in itertools.product(range(-4, 5), repeat=2):
            try:
                expected.append(str(fn(x, y)))
            except ZeroDivisionError:
                expected.append("ZeroDivisionError")

    with TemporaryDirectory() as folder:
        path = Path(folder) / "Probes.lean"
        path.write_text(lean)
        result = subprocess.run(
            ["lake", "env", "lean", str(path)],
            cwd=ROOT,
            capture_output=True,
            text=True,
            timeout=240,
        )
    if result.returncode:
        raise RuntimeError(result.stdout + result.stderr)
    actual = [
        s.removeprefix("PROBE ") for s in result.stdout.splitlines() if s.startswith("PROBE ")
    ]
    if expected != actual:
        raise AssertionError(
            f"expected {len(expected)} probes, found {len(actual)}; "
            f"first discrepancies {[(i, a, b) for i, (a, b) in enumerate(zip(expected, actual, strict=False)) if a != b][:5]}"
        )
    print(
        json.dumps(
            {
                "source_programs": len(PROBES),
                "calls": len(expected),
                "exceptions": expected.count("ZeroDivisionError"),
                "matches": len(actual),
            },
            sort_keys=True,
        )
    )


if __name__ == "__main__":
    main()
