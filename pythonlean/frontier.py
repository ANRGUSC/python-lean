"""Post-hoc replay of every gated top-level function in the four-package panel."""

from hashlib import sha256
from itertools import product
import json
from . import ROOT
from .blind import subjects, Packages, HEADER
from .compiler import val, ls
from .corpus import save
from .production import DEST
from .transfer import observe, check_batch

PINS = {
    "_escape_inner": "447babd8c94de4df7fbb487384bddd4b84ee1e1901cdcc35943eec6cd4e9d4f0",
    "_setattr": "7c8b963a3f3dc6224975c05f9c201ce53c3d2ce3ba0b0a4efe996981c7201125",
    "subfactorial": "56442f8332d5da5af934809aea629c960cdb86dc83e52afa94af0b3d21e5ff6a",
    "unquote_header_value": "3a74f20d78e461ac6c8840b4f4fbbf4610fc7a866ea7b12c72a07bac128b56a9",
}
MODULE = ROOT / "PyLean/PackageFunctions.lean"


def words(chars, n):
    return ["".join(cs) for k in range(n + 1) for cs in product(chars, repeat=k)]


def cases(name):
    if name == "subfactorial":
        return [[i] for i in [*range(-3, 31), 100, 1023, 1024]]
    if name == "_escape_inner":
        return [[s] for s in words("&<>\x22'λx", 3)]
    if name == "_setattr":
        return list(product(["", "a", "'", "λ"], ["", "b", "x + y", "\\", "'"], [False, True]))
    return list(product(words('a"\\λ', 4), [True, False]))


def main():
    data = json.loads((ROOT / "artifacts/production/top.json").read_text())
    keys = []
    emitted = []
    calls = []
    expected = {}
    for r, _, tree, fn in subjects("all"):
        k = r["id"]
        if k not in data:
            continue
        keys.append("PyLean.Frontier." + k)
        src = r["source"]
        if sha256(src.encode()).hexdigest() != PINS[fn.name]:
            raise ValueError("source drift")
        code = Packages(tree, fn).generate(k)
        if sha256(code.encode()).hexdigest() != data[k]:
            raise ValueError("frozen target drift")
        emitted.append(code)
        ns = {"__builtins__": dict(range=range, str=str, bool=bool, ValueError=ValueError)}
        exec(src, ns)
        args = cases(fn.name)
        for j, x in enumerate(args):
            expected[f"{k}.{j}"] = (fn.name, x, observe(ns[fn.name], x))
        for j in range(0, len(args), 40):
            values = ls(ls(map(val, x)) for x in args[j : j + 40])
            calls.append(f"""#eval show IO Unit from do
  let inputs : List (List V) := {values}
  for (x,i) in inputs.zipIdx {j} do
    IO.println ("@{k}." ++ toString i ++ " " ++ displayE (target {k} 128 x))
""")
    if len(keys) != 4:
        raise ValueError("missing case")
    body = HEADER + "namespace PyLean.Frontier\n" + "\n".join(emitted) + "end PyLean.Frontier\n"
    if MODULE.read_text() != body:
        raise ValueError("generated Lean mismatch")
    DEST.mkdir(parents=True, exist_ok=True)
    got, digest = check_batch(calls, body + "open PyLean.Frontier\n", DEST / "Frontier.lean", keys)
    if got.keys() != expected.keys():
        raise ValueError("missing probes")
    records = {name: dict(calls=0, match=0, discrepancies=[]) for name in PINS}
    for k, (name, args, value) in expected.items():
        row = records[name]
        row["calls"] += 1
        if got[k] == value and "!" not in value:
            row["match"] += 1
        else:
            row["discrepancies"].append(dict(args=args, python=value, lean=got[k]))
    # Same counterexample, separate verified streaming compiler.
    code = """import PyLean.Subfactorial
open PyLean.Text.PairLoop
#eval show IO Unit from do
  match target Generated.program 1024 with
  | .ok v => IO.println ("@repair.0 i" ++ toString v ++ "|i1024")
  | .error e => IO.println e
"""
    repair, _ = check_batch([], code, DEST / "Repair.lean", [])
    mismatch = records["subfactorial"]["discrepancies"]
    if (
        len(mismatch) != 1
        or mismatch[0]["args"] != [1024]
        or repair["repair.0"] != mismatch[0]["python"]
    ):
        raise ValueError("counterexample drift")
    save(DEST / "frontier.json", dict(sha256=digest, records=records, streaming_1024_matches=True))
    print([(k, r["calls"], r["match"]) for k, r in records.items()])


if __name__ == "__main__":
    main()
