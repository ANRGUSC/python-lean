"""Directed post-evaluation probes of the two reviewed immutable source spans."""

from hashlib import sha256
from itertools import permutations, product
import subprocess
import json

from . import paircert, replacecert, ROOT
from .corpus import save

DEST = ROOT / "results/production"


def reviewed():
    source = paircert.pinned()
    if (
        sha256(source.encode()).hexdigest()
        != "e6ec86c534aeef29c8ec8116c2a0833270cd64ec0cf9f20a8c3d0747549553e5"
    ):
        raise ValueError("source changed")
    return source


def count(n):
    return sum(all(i != v for i, v in enumerate(p)) for p in permutations(range(n)))


def probes():
    src = reviewed()
    escape = replacecert.pinned()
    if (
        paircert.emit(src) != paircert.PATH.read_text()
        or replacecert.emit(escape) != replacecert.PATH.read_text()
    ):
        raise ValueError("certificate drift")
    env = {"__builtins__": dict(range=range, ValueError=ValueError, str=str)}
    exec(src + "\n" + escape, env)
    values = []
    for i in range(-5, 101):
        try:
            v = env["subfactorial"](i)
        except ValueError:
            if i >= 0:
                raise
            values.append("ValueError")
        else:
            if i < 0 or i <= 9 and count(i) != v:
                raise ValueError(i)
            values.append(str(v))
    alphabet = "&<>\x22'λx"
    strings = ["".join(t) for k in range(4) for t in product(alphabet, repeat=k)]
    expected = values + [env["_escape_inner"](x) for x in strings]
    code = """import PyLean.EscapeSpec
import PyLean.DerangementSpec
open PyLean.Text.PairLoop
def main : IO Unit := do
  for i in [:106] do
    match target Generated.program (Int.ofNat i - 5) with
    | .ok v => IO.println v
    | .error e => IO.println e
  let alphabet := ALPHABET.toList
  let mut words : List (List Char) := [[]]
  for _ in [:4] do
    for w in words do
      IO.println (String.ofList (PyLean.Replace.run PyLean.Replace.Generated.fused w))
    words := words.flatMap fun w => alphabet.map fun c => w ++ [c]
""".replace("ALPHABET", json.dumps(alphabet, ensure_ascii=False))
    DEST.mkdir(exist_ok=True, parents=True)
    file = DEST / "Probes.lean"
    file.write_text(code)
    got = subprocess.check_output(["lake", "env", "lean", "--run", file], text=True).splitlines()
    if expected != got:
        raise ValueError("replay drift")
    # Mutate the proposed target table, then the recurrence, preserving the original text.
    for key, source, marker, bad in [
        (
            "escape",
            replacecert.emit(escape),
            "def fused : Rules",
            lambda s: s.replace("&amp;", "&AMP;", 1),
        ),
        (
            "pair",
            paircert.emit(src),
            "theorem inductive_step",
            lambda s: s.replace("((1 : Int)*k+(1))", "((2 : Int)*k+(1))", 1),
        ),
    ]:
        before, after = source.split(marker)
        if key == "pair":
            # Use the prebuilt, already source-checked update definitions.
            before = "import PyLean.Subfactorial\nnamespace PyLean.Text.PairLoop.Generated\n"
            after = after.split("theorem invariant")[0] + "end PyLean.Text.PairLoop.Generated\n"
            marker = "theorem wrong_step"
        test = DEST / (key + ".lean")
        test.write_text(before + marker + bad(after))
        result = subprocess.run(["lake", "env", "lean", test], text=True, capture_output=True)
        (DEST / (key + ".log")).write_text(result.stdout + result.stderr)
        if (
            not result.returncode
            or ("fused = table rules" if key == "escape" else "error: `grind` failed")
            not in result.stdout
            or (
                "error" not in result.stdout
                or "maximum" in result.stdout
                or "unknown identifier" in result.stdout.lower()
            )
        ):
            raise ValueError("inconclusive mutant " + key)
    save(
        DEST / "checks.json",
        dict(
            strings=len(strings),
            integers=len(values),
            enumerated=list(range(10)),
            output_sha256=sha256(json.dumps(expected).encode()).hexdigest(),
            rejected_mutants=2,
        ),
    )


if __name__ == "__main__":
    probes()
