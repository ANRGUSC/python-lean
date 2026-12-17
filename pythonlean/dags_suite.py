"""Bounded outcome tests of all top-level SAGA scheduler exports at the PR #75 pin."""

import argparse
from collections import Counter
from dataclasses import asdict
import json
import os
from pathlib import Path
import random
import signal
import subprocess
import sys
import time

from .dags import (
    ART,
    Job,
    LOCK,
    instance,
    lean_stream,
    measure,
    observe,
    optimum,
    payload,
    save,
    shapes,
    verify,
    violations,
)

POLICIES = {
    "MCTScheduler": "completion",
    "METScheduler": "execution",
    "MSTScheduler": "start",
    "FastestNodeScheduler": "fastest",
    "OLBScheduler": "available",
}


def load(path):
    """Import the complete, unchanged package. The replay kit normally loads just HEFT."""
    path = path.resolve()
    sha = LOCK["pr75"]["revision"]
    git = ["git", "-C", str(path)]
    if subprocess.check_output([*git, "rev-parse", "HEAD"], text=True).strip() != sha:
        raise ValueError("wrong SAGA commit")
    if subprocess.check_output(
        [*git, "status", "--porcelain", "--untracked-files=all", "--", "src/saga"]
    ):
        raise ValueError("changed SAGA sources")
    sys.path.insert(0, str(path / "src"))
    import saga.schedulers as schedules

    if Path(schedules.__file__).resolve() != path / "src/saga/schedulers/__init__.py":
        raise RuntimeError("wrong SAGA location")
    if len(set(schedules.__all__)) != 24:
        raise RuntimeError("expected 24 exports")
    return schedules


def cases():
    for n, edges in shapes():
        for costs in [(2,) * n, tuple(2 + 2 * (i % 2) for i in range(n))]:
            yield "plain", Job(costs, edges)
            yield "release", Job(costs, edges, now=2)
            yield "pinned", Job(costs, edges, masks=(3,) * (n - 1) + (1,))
            yield "resume", Job(costs, edges, prefix=True)


def scheduler(lib, name):
    if name == "HybridScheduler":
        return lib.HybridScheduler(schedulers=[lib.HeftScheduler(), lib.CpopScheduler()])
    if name == "SMTScheduler":
        return lib.SMTScheduler(solver_name="z3")
    return getattr(lib, name)()


def exercise(lib, name, j, lean):
    import numpy as np

    random.seed(0)
    np.random.seed(0)
    net, g, initial = instance(j)
    alg = scheduler(lib, name)
    nodes = [int(p.name) for p in net.nodes]
    topo = [int(t.name) for t in g.topological_sort()]
    supplied = initial if j.masks or j.prefix else None
    target = None
    if lean is not None and name in POLICIES and not j.prefix:
        target = lean(dict(**payload(j, nodes, topo, True), policy=POLICIES[name]))

    def expired(_signal, _frame):
        raise TimeoutError("scheduler exceeded budget")

    previous = signal.signal(signal.SIGALRM, expired)
    start = time.perf_counter()
    try:
        signal.setitimer(signal.ITIMER_REAL, 30 if name == "SMTScheduler" else 1)
        try:
            result = alg.schedule(net, g, supplied, float(j.now))
        finally:
            signal.setitimer(signal.ITIMER_REAL, 0)
            signal.signal(signal.SIGALRM, previous)
    except Exception as exc:
        elapsed = time.perf_counter() - start
        issues = ["exception:" + type(exc).__name__]
        data = dict(exception=type(exc).__name__, schedule=observe(initial, nodes))
    else:
        elapsed = time.perf_counter() - start
        schedule = observe(result, nodes)
        issues = violations(j, schedule)
        data = dict(exception=None, schedule=schedule)
        if not issues:
            span = max(t["stop"] for row in schedule for t in row["tasks"])
            if result.makespan != span:
                issues.append("makespan")
    if target is not None and target != data:
        save("policy-mismatch.json", dict(scheduler=name, job=asdict(j), python=data, lean=target))
        raise AssertionError("policy mismatch: see results/dags/policy-mismatch.json")
    return dict(input=asdict(j), python=data, issues=issues), elapsed


def run(lib):
    rows = {}
    witnesses = {}
    times = {}
    optimums = {j: optimum(j) for group, j in cases() if group == "plain"}
    for name in lib.__all__:
        counts = Counter(calls=0, valid=0, plain_optimal=0)
        groups = {}
        elapsed = 0.0
        for group, j in cases():
            record, dt = exercise(lib, name, j, None)
            elapsed += dt
            counts["calls"] += 1
            outcomes = groups.setdefault(group, Counter())
            issues = record["issues"]
            if not issues:
                counts["valid"] += 1
                outcomes["valid"] += 1
                if group == "plain":
                    span = max(
                        t["stop"] for row in record["python"]["schedule"] for t in row["tasks"]
                    )
                    optimum_time = optimums[j]
                    if span < optimum_time:
                        raise AssertionError("independent optimum inconsistent")
                    if span == optimum_time:
                        counts["plain_optimal"] += 1
                    if name in ("SMTScheduler", "BruteForceScheduler"):
                        tolerance = 1e-3 if name == "SMTScheduler" else 0
                        if span > optimum_time + tolerance:
                            issues.append("objective")
                            record.update(span=span, optimum=optimum_time)
            if issues:
                category = ",".join(issues)
                outcomes[category] += 1
                key = f"{name}/{group}/{category}"
                if key not in witnesses:
                    check, _ = exercise(lib, name, j, None)
                    if check["python"] != record["python"]:
                        raise AssertionError(f"unstable trace {key}")
                    witnesses[key] = record
        rows[name] = dict(counts=counts, profiles=groups)
        times[name] = round(elapsed, 6)
        print(name, dict(counts), flush=True)
    return rows, witnesses, times


def finite_control(lib):
    """Positive control. Use finite self-link bandwidth instead of infinity."""
    results = []
    for group, j in cases():
        if group != "plain":
            continue
        job = Job(j.cost, j.edges, finite_local=True)
        record, _ = exercise(lib, "SMTScheduler", job, None)
        best = optimum(job)
        out = record["python"]
        actual = max((t["stop"] for row in out["schedule"] for t in row["tasks"]), default=None)
        passed = not record["issues"] and best <= actual <= best + 1e-3
        results.append(dict(observation=record, optimum=best, makespan=actual, epsilon_pass=passed))
    return results


def verify_smt(results, check):
    # Multiple optimum schedules can satisfy identical constraints. Replay
    # and validate both allocations rather than depending on the solver's tie.
    save("smt.json", results)
    if not check:
        return
    archived = json.loads((ART / "smt.json").read_text())
    for old, new in zip(archived, results, strict=True):
        original = old["observation"]["input"]
        if original != json.loads(json.dumps(new["observation"]["input"])):
            raise AssertionError("SMT input drift")
        j = Job(**original)
        best = optimum(j)
        for data in (old, new):
            result = data["observation"]["python"]
            rows = result["schedule"]
            if result["exception"] or violations(j, rows) or data["observation"]["issues"]:
                raise AssertionError("SMT feasibility")
            actual = max(t["stop"] for row in rows for t in row["tasks"])
            if (
                actual != data["makespan"]
                or not data["epsilon_pass"]
                or data["optimum"] != best
                or not best <= actual <= best + 1e-3
            ):
                raise AssertionError("SMT optimum certificate")


def policies(lib):
    rows = {}
    with lean_stream("DagMain.lean") as lean:
        for name, policy in POLICIES.items():
            outcomes = Counter()
            for _, j in cases():
                if j.prefix:
                    continue
                data, _ = exercise(lib, name, j, lean)
                outcomes[data["python"]["exception"] or "success"] += 1
            rows[name] = dict(policy=policy, matches=sum(outcomes.values()), outcomes=outcomes)
    return rows


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--saga", type=Path, required=True)
    parser.add_argument("--check", action="store_true")
    parser.add_argument("--stage", choices=("all", "python", "policies", "finite"), default="all")
    args = parser.parse_args()
    if os.environ.get("PYTHONHASHSEED") != "0":
        os.execve(
            sys.executable,
            [sys.executable, "-m", "pythonlean.dags_suite", *sys.argv[1:]],
            {**os.environ, "PYTHONHASHSEED": "0"},
        )
    lib = load(args.saga)
    if args.stage == "finite":
        # PySMT invokes native Z3. Run these controls without a sampling thread
        # or solver objects left over from the infinite-bandwidth profile.
        print(json.dumps(finite_control(lib), allow_nan=False))
        return
    if args.stage in ("all", "python"):
        with measure() as resources:
            rows, witnesses, times = run(lib)
            child = subprocess.run(
                [
                    sys.executable,
                    "-X",
                    "faulthandler",
                    "-m",
                    "pythonlean.dags_suite",
                    "--stage",
                    "finite",
                    "--saga",
                    str(args.saga),
                ],
                stdout=subprocess.PIPE,
                text=True,
                check=True,
                timeout=850,
            )
            finite = json.loads(child.stdout)
        verify_smt(finite, args.check)
        verify("suite.json", dict(revision=LOCK["pr75"]["revision"], schedulers=rows), args.check)
        verify("witnesses.json", witnesses, args.check)
        save("suite-resources.json", dict(**resources, scheduler_seconds=times))
    if args.stage in ("all", "policies"):
        with measure() as policy_cost:
            results = policies(lib)
        verify("policies.json", results, args.check)
        save("policies-resources.json", policy_cost)


if __name__ == "__main__":
    main()
