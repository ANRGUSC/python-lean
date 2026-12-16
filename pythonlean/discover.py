"""Mine safety implications and compile selected candidates into checked Lean goals."""

from collections import Counter
from pathlib import Path
import subprocess

from scout.engine import run
from scout.miner import propose
from scout.patterns import A, G, I, render

from .check import (
    PATCHED,
    ROUNDING,
    cases,
    coverage,
    explore,
    lean_process,
    replay,
    save,
    unrestricted,
)


def observe(r):
    i, p = r["input"], r["python"]
    return dict(
        feasible=bool(r["feasible_min"]),
        unrestricted=unrestricted(r),
        nonempty=bool(i["rows"]),
        idle=not any(x["busy"] for x in i["rows"]),
        chosen=bool(p["choice"]),
        failed=bool(p["exception"]),
        minimum=bool(p["choice"]) and p["choice"] == r["feasible_min"],
        unchanged=p["schedule"] == [dict(node=x["node"], tasks=x["busy"]) for x in i["rows"]],
    )


def mine(records):
    # Identical truth vectors are indistinguishable for these state predicates.
    counts = Counter(tuple(k for k, v in observe(r).items() if v) for r in records)
    evidence = ("feasible", "unrestricted", "nonempty", "idle")
    roles = {a: "evidence" if a in evidence else "outcome" for a in observe(records[0])}
    graph = dict(
        format="scout/1",
        mode="Terminal",
        initial=list(range(len(counts))),
        atoms=dict.fromkeys(roles, "state"),
        rows=[dict(actions=[], truth=list(t)) for t in sorted(counts)],
    )
    pool, _, _ = propose(graph, dict(roles=roles, windows=[]))
    jobs = {}
    for q in pool:
        if q.family == "guard" and q.scope == "global":
            f, _, _ = q.compile(graph["atoms"])
            jobs[q.args] = (f, ())

    def evaluate(batch):
        verdicts = run(graph, list(batch.values()))
        results = {}
        for key, job in batch.items():
            support = sum(n for t, n in counts.items() if set(key[:-1]) <= set(t))
            failures = sum(
                n for t, n in counts.items() if set(key[:-1]) <= set(t) and key[-1] not in t
            )
            status = verdicts[job]["verdict"]
            if status != ("Violated" if failures else "Verified"):
                raise ValueError((key, status, failures))
            results[key] = dict(
                formula=render(job[0]), activated=support, failures=failures, status=status
            )
        return results

    first = evaluate(jobs)
    target = ("feasible", "minimum")
    refinement = {}
    if first[target]["failures"]:
        refinement = evaluate(
            {
                ("feasible", k, "minimum"): (G(I(A("feasible", k), "minimum")), ())
                for k in evidence[1:]
            }
        )
    supported = [k for k, r in refinement.items() if r["activated"] and not r["failures"]]
    best = max(supported, key=lambda k: refinement[k]["activated"]) if supported else target
    return dict(
        signatures=len(counts),
        candidates=list(first.values()),
        refinement=list(refinement.values()),
        selected=list(best),
        original=first[target],
    )


def prove(result, out):
    # Restricted discharge library. A bounded result never enters Lean as a hypothesis.
    guard = result["selected"]
    if guard == ["feasible", "unrestricted", "minimum"] and not PATCHED:
        goal = """theorem broad_false : ¬ ∀ i, Valid i → HasFeasible i → Optimal i (Python.decision i) :=
  refutation

theorem refined (i : Input) (v : Valid i) (_ : HasFeasible i) (u : Unrestricted i) :
    Optimal i (Python.decision i) := source_optimal i v u
#print axioms broad_false
#print axioms refined"""
    elif guard == ["feasible", "minimum"] and PATCHED:
        goal = """theorem broad (i : Input) (v : Valid i) (f : HasFeasible i) :
    Optimal i (Patched.source i) := Patched.source_minimum i v f
#print axioms broad"""
    else:
        raise ValueError("No proof rule for discovered property")
    path = out / "Discovered.lean"
    path.write_text("import PyLean.Patched\nopen PyLean.Heft\n\n" + goal + "\n")
    subprocess.run(["lake", "env", "lean", str(path)], check=True)


def main():
    out = Path("results") / ("pr75" if PATCHED else "base")
    records = []
    with lean_process() as lean, coverage() as lines:
        exact = explore(
            list(cases()),
            lean,
            out / "exact",
            set() if PATCHED else {"feasible_implies_minimum"},
            records,
        )
        explore(
            [ROUNDING],
            lean,
            out / "rounding",
            {"choice", "schedule", "feasible_implies_minimum", "unrestricted_minimum"},
        )
        for d in ("rounding", "exact"):
            for p in sorted((out / d).glob("*.json")):
                if p.stem != "summary":
                    replay(p, lean)
    result = mine(records)
    save(out / "report.json", dict(exact=exact, lines=lines, discovery=result))
    print(result["selected"], result["original"])
    prove(result, out)


if __name__ == "__main__":
    main()
