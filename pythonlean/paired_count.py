"""Matched finite objectives on the post-evaluation derangement routine."""

from hashlib import sha256
import os
import shutil
from . import ROOT, paircert
from .production import DEST, reviewed, count
from .paired_laws import balanced_run, classify
from .corpus import save


def proposal(method, src, truth, mutant):
    values = truth.copy()
    if mutant:
        values[-1] += 1
    if method == "lean":
        claims = " ∧\n  ".join(
            f"semantics original {i} = some (.ok {v})" for i, v in enumerate(values)
        )
        proof = ", ".join(
            f"by rw [show ({i} : Int) = ↑({i} : Nat) by rfl, value]; rfl"
            for i in range(len(values))
        )
        return (
            paircert.emit(src)
            + f"""
namespace PyLean.Text.PairLoop.Generated
theorem finite_count :
  {claims} := by
  exact ⟨{proof}⟩
#print axioms finite_count
end PyLean.Text.PairLoop.Generated
"""
        )
    typed = src.replace("subfactorial(n):", "subfactorial(n: int) -> int:")
    if method == "esbmc":
        return (
            typed
            + "\n\n"
            + "".join(f"assert subfactorial({i}) == {v}\n" for i, v in enumerate(values))
        )
    clauses = "".join(
        f"    Ensures(Implies(n == {i}, Result() == {v}))\n" for i, v in enumerate(values)
    )
    # Give Nagini a finite prefix invariant derived from the same independent oracle.
    hints = "".join(
        f"        Invariant(Implies(i == {i}, sf == {v} and adj == {(-1) ** i}))\n"
        for i, v in enumerate([1] + truth)
    )
    annotated = (
        "from nagini_contracts.contracts import Requires, Ensures, Implies, Result, Invariant\n"
        + typed.replace(
            "    if n < 0:\n        raise ValueError",
            "    Requires(0 <= n and n <= 8)\n" + clauses + "    assert n >= 0",
        ).replace("        sf = sf * i", hints + "        sf = sf * i")
        + "\n"
    )

    if method == "nagini_while":
        return annotated.replace(
            "    for i in range(n + 1):",
            "    i = 0\n    while i < n + 1:\n        Invariant(0 <= i and i <= n + 1)",
        ).replace("        adj = -adj", "        adj = -adj\n        i += 1")
    return annotated


def main():
    src = reviewed()
    oracle = [count(i) for i in range(9)]
    os.environ["LEAN_PATH"] = str(ROOT / ".lake/build/lib/lean")
    rows = []
    for mutant in (False, True):
        for method in ("lean", "nagini", "esbmc", "nagini_while"):
            verifier = method.split("_")[0]
            work = DEST / (method + str(int(mutant)))
            work.mkdir(parents=True, exist_ok=True)
            file = work / ("Subject.lean" if method == "lean" else "subject.py")
            code = proposal(method, src, oracle, mutant)
            file.write_text(code)
            exe = shutil.which(verifier)
            if not exe:
                raise ValueError(method)
            args = [exe, str(file)]
            if method == "esbmc":
                args += ["--unwind", "16"]
            rc, out, metrics = balanced_run(args, work, 120)
            if "limit" in metrics:
                status = metrics["limit"]
            elif method == "lean":
                if rc == 0 and "finite_count' depends on axioms" in out and "sorry" not in out:
                    status = "verified"
                elif rc and "Tactic `rfl` failed" in out and "maximum" not in out:
                    status = "unproved"
                else:
                    status = "tool error"
            else:
                status = classify(verifier, rc, out)
            row = dict(
                method=method,
                mutant=mutant,
                status=status,
                rc=rc,
                sha256=sha256(code.encode()).hexdigest(),
                **metrics,
            )
            rows.append(row)
            print(row, flush=True)
            save(DEST / "comparison.json", dict(oracle=oracle, runs=rows))
    if [r["status"] for r in rows if r["method"] == "lean"] != ["verified", "unproved"]:
        raise ValueError("Lean control failure")
    if any(r["mutant"] and r["status"] in ["verified", "bounded success"] for r in rows):
        raise ValueError("false positive")


if __name__ == "__main__":
    main()
