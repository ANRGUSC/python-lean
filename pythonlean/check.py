"""Compare unmodified CPython with the Lean executable on Stateright-TL transitions."""

import argparse
from collections import Counter
from contextlib import contextmanager
from dataclasses import asdict
import dis
import json
from pathlib import Path
import subprocess
import sys

import stateright as sr

from . import ROOT
from .sources import PATCHED
from .instances import Case, HeftScheduler, ROUNDING, Schedule, cases, oracle, python_run


def dump(x):
    return json.dumps(x, sort_keys=True, separators=(",", ":"))


def save(path, data):
    path.parent.mkdir(exist_ok=True, parents=True)
    path.write_text(json.dumps(data, sort_keys=True, indent=2) + "\n")


@contextmanager
def lean_process(mode=None):
    with subprocess.Popen(
        [ROOT / ".lake/build/bin/heft", *([mode] if mode else ["pr75"] if PATCHED else [])],
        stdin=subprocess.PIPE,
        stdout=subprocess.PIPE,
        text=True,
    ) as proc:

        def run(inp):
            proc.stdin.write(dump(inp) + "\n")
            proc.stdin.flush()
            line = proc.stdout.readline()
            if not line:
                raise RuntimeError("Lean process stopped")
            return json.loads(line)

        try:
            yield run
        finally:
            proc.stdin.close()
            if proc.wait(timeout=10):
                raise RuntimeError("Lean failed")


@contextmanager
def coverage():
    """Count distinct executable CPython source lines, excluding the def line."""
    functions = [HeftScheduler.schedule, Schedule.get_earliest_start_time, Schedule.add_task]
    hit = {fn.__code__: set() for fn in functions}
    result = {}
    tool = sys.monitoring.COVERAGE_ID
    sys.monitoring.use_tool_id(tool, "heft")
    try:
        sys.monitoring.register_callback(
            tool, sys.monitoring.events.LINE, lambda code, line: hit[code].add(line)
        )
        for code in hit:
            sys.monitoring.set_local_events(tool, code, sys.monitoring.events.LINE)
        yield result
    finally:
        for code, lines in hit.items():
            sys.monitoring.set_local_events(tool, code, 0)
            all_lines = {n for _, n in dis.findlinestarts(code) if n and n != code.co_firstlineno}
            result[code.co_qualname] = dict(
                hit=len(lines & all_lines), total=len(all_lines), missed=sorted(all_lines - lines)
            )
        sys.monitoring.register_callback(tool, sys.monitoring.events.LINE, None)
        sys.monitoring.free_tool_id(tool)


def evaluate(case, lean):
    inp, py = python_run(case)
    target = lean(inp)
    expected, bids = oracle(inp)
    return dict(
        case=asdict(case),
        input=inp,
        python=py,
        lean=target,
        feasible_min=expected,
        tie=bool(expected and sum(x["stop"] == expected["stop"] for x in bids) > 1),
    )


def matches(r, field):
    fields = ("exception", "offender") if field == "exception" else (field,)
    return all(r["python"][k] == r["lean"][k] for k in fields)


def broad(r):
    return r["feasible_min"] is None or r["python"]["choice"] == r["feasible_min"]


def unrestricted(r):
    return all(p["allowed"] for p in r["input"]["rows"])


def exact_failure(r):
    i = r["input"]
    if i["already"] or unrestricted(r):
        return True
    first = next(p["node"] for p in i["rows"] if not p["allowed"])
    expected = [dict(node=p["node"], tasks=p["busy"]) for p in i["rows"]]
    return r["python"] == dict(
        exception="ConstraintViolation", offender=first, choice=None, schedule=expected
    )


PROPERTIES = {
    field: (lambda r, k=field: matches(r, k)) for field in ("choice", "exception", "schedule")
}
PROPERTIES.update(
    feasible_implies_minimum=broad,
    unrestricted_minimum=lambda r: not unrestricted(r) or broad(r),
    first_forbidden_aborts=exact_failure,
)


def eligible_failure(r):
    i = r["input"]
    if i["already"] or any(p["allowed"] for p in i["rows"]):
        return True
    return r["python"]["exception"] == "ConstraintViolation" and r["python"]["schedule"] == [
        dict(node=p["node"], tasks=p["busy"]) for p in i["rows"]
    ]


if PATCHED:
    del PROPERTIES["first_forbidden_aborts"]
    PROPERTIES["no_eligible_aborts"] = eligible_failure


def explore(domain, lean, out, expected_failures, collect=None):
    groups = {}
    for c in domain:
        groups.setdefault(len(c.speeds), []).append(c)
    results = {}

    # State key contains the complete post-state, so replay recomputes and
    # compares the two executions, even if a query inspected only one field.
    def transitions(s):
        kind, data = s
        if kind == "root":
            for n in groups:
                yield f"processors={n}", ("size", n)
        if kind == "size":
            for case in groups[data]:
                yield dump(asdict(case)), ("instance", case)
        if kind == "instance":
            record = evaluate(data, lean)
            results[data] = record
            yield "schedule", ("observed", dump(record))

    m = sr.Model([("root", None)], transitions)
    props = [
        sr.invariant(name, lambda s, f=f: s[0] != "observed" or f(json.loads(s[1])))
        for name, f in PROPERTIES.items()
    ]
    report = m.check(*props, backend="stateright-tl")
    if report.complete is None or len(results) != len(domain):
        raise RuntimeError("incomplete exploration")
    verdicts = {r.name: r.verdict for r in report.results}
    for r in report.results:
        if r.trace:
            m.replay(r.trace, report.mode)
            final = r.trace.prefix[-1].to
            record = json.loads(final[1])
            if PROPERTIES[r.name](record):
                raise AssertionError("non-violating trace")
            save(
                out / (r.name + ".json"),
                dict(property=r.name, actions=[h.action for h in r.trace.prefix], record=record),
            )

    counts = Counter()
    for rec in results.values():
        if collect is not None:
            collect.append(rec)
        inp, py = rec["input"], rec["python"]
        counts[py["exception"] or ("skip" if inp["already"] else "commit")] += 1
        counts["ties_on_success"] += int(rec["tie"] and py["choice"] is not None)
        counts["partial"] += int(any(p["busy"] for p in inp["rows"]))
        counts["parents"] += int(rec["case"]["parents"])
        counts["feasible"] += int(rec["feasible_min"] is not None)
        counts["unrestricted_feasible"] += int(
            unrestricted(rec) and rec["feasible_min"] is not None
        )
        for name, prop in PROPERTIES.items():
            counts[name + "_violations"] += int(not prop(rec))
    summary = dict(
        instances=len(results),
        backend=report.backend,
        graph=asdict(report.complete),
        counts=dict(counts),
        verdicts=verdicts,
    )
    save(out / "summary.json", summary)
    for name in PROPERTIES:
        expected = "Violated" if name in expected_failures else "Verified"
        if verdicts[name] != expected:
            raise AssertionError(f"{name} was {verdicts[name]}, expected {expected}, see {out}")
    return summary


def replay(path, lean):
    record = json.loads(path.read_text())["record"]
    actual = evaluate(Case.load(record["case"]), lean)
    if dump(actual) != dump(record):
        raise AssertionError(f"Replay differs: {path}. Check PYTHONHASHSEED and dependencies.")
    print(f"Replayed {path.name}: {actual['python']['exception'] or actual['python']['choice']}")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--replay", type=Path, nargs="+")
    parser.add_argument("--out", type=Path, default=ROOT / "results")
    args = parser.parse_args()
    with lean_process() as lean:
        if args.replay:
            for path in args.replay:
                replay(path, lean)
            return
        with coverage() as lines:
            main = explore(list(cases()), lean, args.out / "exact", {"feasible_implies_minimum"})
        rounding = explore(
            [ROUNDING],
            lean,
            args.out / "rounding",
            {"choice", "schedule", "feasible_implies_minimum", "unrestricted_minimum"},
        )
        for mask in (1, 2):
            rec = evaluate(Case((1, 1), (0, 0), mask, cost=1), lean)
            order = "eligible-first" if rec["input"]["rows"][0]["allowed"] else "forbidden-first"
            save(args.out / f"{order}.json", {"record": rec})
        summary = dict(exact=main, rounding=rounding, lines=lines)
        save(args.out / "summary.json", summary)
        print(json.dumps(summary, indent=2))


if __name__ == "__main__":
    main()
