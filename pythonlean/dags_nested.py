"""Exercise SAGA's nested schedulers with their actual Python APIs."""

import argparse
import ast
from collections import Counter
from dataclasses import asdict, replace
from functools import partial
import os
from pathlib import Path
import random
import signal
import sys
from types import SimpleNamespace
import warnings

from .dags import LOCK, Job, instance, measure, observe, optimum, save, verify, violations
from .dags_suite import cases, load, run


def inventory(root):
    """Audit the denominator from the pinned source, including non-exported classes."""
    rows = {}
    for path in sorted(root.rglob("*.py")):
        for cls in ast.parse(path.read_text()).body:
            if not isinstance(cls, ast.ClassDef):
                continue
            bases = [ast.unparse(base) for base in cls.bases]
            if any(x.endswith("Scheduler") for x in bases):
                if cls.name in rows:
                    raise AssertionError("ambiguous class name")
                rows[cls.name] = str(path.relative_to(root))
    return rows


def parametric():
    from saga.schedulers.parametric import ParametricScheduler
    from saga.schedulers.parametric.components import GreedyInsert, UpwardRanking

    return ParametricScheduler(initial_priority=UpwardRanking(), insert_task=GreedyInsert())


def nested(lib):
    from saga.schedulers import online, throughput
    from saga.schedulers.parametric import components as c

    factories = dict(
        FIFOScheduler=online.FIFOScheduler,
        FrontierHeftScheduler=online.FrontierHeftScheduler,
        InspiritFIFOScheduler=partial(online.InspiritFIFOScheduler, threshold=1, delta_ready=1),
        InspiritScheduler=lambda: throughput.InspiritScheduler(
            scheduler=lib.HeftScheduler(), threshold=1, delta_ready=1
        ),
        MaxTPScheduler=throughput.MaxTPScheduler,
        MTScheduler=throughput.MTScheduler,
        MultiObjScheduler=throughput.MultiObjScheduler,
        ParametricScheduler=parametric,
        ParametricSufferageScheduler=lambda: c.ParametricSufferageScheduler(scheduler=parametric()),
        ParametricKDepthScheduler=lambda: c.ParametricKDepthScheduler(
            scheduler=parametric(), k_depth=1
        ),
    )
    return SimpleNamespace(__all__=sorted(factories), **factories)


def stochastic(lib):
    from saga.schedulers.online import OnlineHEFT
    from saga.schedulers.parametric.online import OnlineParametricScheduler
    from saga.schedulers.stochastic import (
        EstimateStochasticScheduler,
        MeanHeftScheduler,
        SheftScheduler,
    )

    return dict(
        OnlineHEFT=OnlineHEFT,
        OnlineParametricScheduler=lambda: OnlineParametricScheduler(
            scheduler=parametric(), estimate=lambda rv: rv.mean()
        ),
        EstimateStochasticScheduler=lambda: EstimateStochasticScheduler(
            lib.HeftScheduler(), estimate=lambda rv: rv.mean()
        ),
        MeanHeftScheduler=MeanHeftScheduler,
        SheftScheduler=SheftScheduler,
    )


def sample(make, j, seed):
    import numpy as np
    from saga.stochastic import StochasticNetwork, StochasticTaskGraph, StochasticSchedule
    from saga.utils.random_variable import RandomVariable

    random.seed(seed)
    np.random.seed(seed)
    links = [("0", "1", 1)]
    if j.finite_local:
        links.extend([("0", "0", 1), ("1", "1", 1)])
    net = StochasticNetwork.create([(str(i), v) for i, v in enumerate(j.speed)], links)
    # A real two-point distribution for each task. Link sizes and speeds are deterministic.
    support = [(c, c + 2) for c in j.cost]
    graph = StochasticTaskGraph.create(
        [(str(i), RandomVariable(samples=list(pair))) for i, pair in enumerate(support)],
        [(str(a), str(b), d) for a, b, d in j.edges],
    )
    scheduler = make()
    result = dict(job=asdict(j), seed=seed, support=support)

    def expired(_signal, _frame):
        raise TimeoutError("stochastic scheduler exceeded budget")

    phase = "schedule"
    with warnings.catch_warnings(record=True) as caught:
        warnings.simplefilter("always", RuntimeWarning)
        previous = signal.signal(signal.SIGALRM, expired)
        try:
            signal.setitimer(signal.ITIMER_REAL, 2)
            out = scheduler.schedule(net, graph)
            if isinstance(out, StochasticSchedule):
                phase = "sample"
                out = out.sample()
        except Exception as exc:
            result["issues"] = [phase + ":" + type(exc).__name__]
        else:
            actual = tuple(out.task_graph.get_task(str(i)).cost for i in range(len(j.cost)))
            rows = observe(out, [0, 1])
            issues = violations(replace(j, cost=actual), rows)
            if any(c not in pair for c, pair in zip(actual, support, strict=True)):
                issues.append("outside_support")
            if not issues and max(t["stop"] for row in rows for t in row["tasks"]) != out.makespan:
                issues.append("makespan")
            result.update(cost=actual, schedule=rows, issues=issues)
        finally:
            signal.setitimer(signal.ITIMER_REAL, 0)
            signal.signal(signal.SIGALRM, previous)
        result["runtime_warnings"] = sorted(
            {str(w.message) for w in caught if issubclass(w.category, RuntimeWarning)}
        )
    return result


def stochastic_runs(factories):
    cases_run = {}
    samples = {}
    for name, make in factories.items():
        outcomes = {}
        for group, job in cases():
            if group != "plain":
                continue
            for local in (False, True):
                profile = "finite" if local else "default"
                counts = outcomes.setdefault(profile, Counter())
                for seed in [0, 1]:
                    j = replace(job, finite_local=local)
                    record = sample(make, j, seed)
                    status = ",".join(record["issues"]) or "valid"
                    counts[status] += 1
                    counts["with_runtime_warning"] += int(bool(record["runtime_warnings"]))
                    key = f"{name}/{profile}/{status}"
                    if key not in samples:
                        if sample(make, j, seed) != record:
                            raise AssertionError("unstable stochastic witness")
                        samples[key] = record
        cases_run[name] = outcomes
        print(name, outcomes, flush=True)
    return cases_run, samples


def lookahead(lib):
    """Trace actual sub-scheduler returns, then repeat with no instrumentation."""
    from saga.schedulers.parametric import ParametricScheduler

    job = Job((2, 2), ((0, 1, 3),), speed=(2, 1))
    options = []
    inner = ParametricScheduler.schedule.__code__
    outer = type(lib.ParametricKDepthScheduler()).schedule.__code__

    def capture(frame, event, value):
        if event == "return" and frame.f_code is inner and frame.f_back.f_code is outer:
            bindings = frame.f_back.f_locals
            rows = observe(value, [0, 1])
            options.append(
                dict(
                    task=int(bindings["task_name"]),
                    node=int(bindings["node"].name),
                    prediction=rows,
                )
            )

    def call():
        net, g, _ = instance(job)
        return observe(lib.ParametricKDepthScheduler().schedule(net, g), [0, 1])

    previous = sys.getprofile()
    try:
        sys.setprofile(capture)
        traced = call()
    finally:
        sys.setprofile(previous)
    actual = call()
    if actual != traced or violations(job, actual):
        raise AssertionError("unreproducible KDepth witness")
    for item in options:
        rows = item["prediction"]
        if violations(job, rows):
            raise AssertionError("invalid candidate")
        item["makespan"] = max(t["stop"] for row in rows for t in row["tasks"])
    prediction = {x["node"]: x["makespan"] for x in options if x["task"] == 0}
    chosen = next(row["node"] for row in actual if any(t["task"] == 0 for t in row["tasks"]))
    if len(options) != 4 or prediction != {0: 2, 1: 4} or chosen != 1 or optimum(job) != 2:
        raise AssertionError("KDepth result changed")
    return dict(
        job=asdict(job),
        forecasts=options,
        chosen_source_node=chosen,
        result=actual,
        optimum=optimum(job),
    )


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--saga", type=Path, required=True)
    parser.add_argument("--check", action="store_true")
    args = parser.parse_args()
    if os.environ.get("PYTHONHASHSEED") != "0":
        os.execve(
            sys.executable,
            [sys.executable, "-m", "pythonlean.dags_nested", *sys.argv[1:]],
            {**os.environ, "PYTHONHASHSEED": "0"},
        )
    lib = load(args.saga)
    files = inventory(args.saga / "src/saga/schedulers")
    other = nested(lib)
    factories = stochastic(lib)
    if set(files) != set(lib.__all__) | set(other.__all__) | set(factories):
        raise AssertionError(files)
    verify("lookahead.json", lookahead(other), args.check)
    with measure() as cost:
        rows, witnesses, times = run(other)
        randomized, samples = stochastic_runs(factories)
    output = dict(
        revision=LOCK["pr75"]["revision"],
        inventory=files,
        deterministic=rows,
        stochastic=randomized,
    )
    verify("nested.json", output, args.check)
    verify("nested-witnesses.json", dict(**witnesses, **samples), args.check)
    save("nested-resources.json", dict(**cost, deterministic_seconds=times))


if __name__ == "__main__":
    main()
