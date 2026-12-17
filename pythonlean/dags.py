"""Complete DAG replays. Independent integer oracle, unmodified SAGA and Lean."""

import argparse
from collections import Counter
from contextlib import contextmanager
from dataclasses import asdict, dataclass
from itertools import combinations, permutations, product
import json
from math import isfinite
import os
import re
import subprocess
import sys
import threading
import time

from . import ROOT
from .sources import LOCK, PATCHED, check_source

ART = ROOT / "artifacts/dags"
OUT = ROOT / "results/dags"


@dataclass(frozen=True)
class Job:
    cost: tuple[int, ...]
    edges: tuple[tuple[int, int, int], ...]
    speed: tuple[int, int] = (1, 2)
    masks: tuple[int, ...] = ()
    now: int = 0
    prefix: bool = False
    finite_local: bool = False

    def allowed(self, task, node):
        return not self.masks or bool(self.masks[task] & (1 << node))


def shapes():
    """Every increasing labelled edge set on 2 to 4 vertices with unique source/sink."""
    for n in range(2, 5):
        pairs = list(combinations(range(n), 2))
        for included in product((0, 1), repeat=len(pairs)):
            arcs = [(s, t, 3) for (s, t), take in zip(pairs, included, strict=True) if take]
            if {s for s, _, _ in arcs} == set(range(n - 1)) and {t for _, t, _ in arcs} == set(
                range(1, n)
            ):
                yield n, tuple(arcs)


def grid():
    for n, arcs in shapes():
        for costs, speed, now in product(
            [
                (2,) * n,
                tuple(2 + 2 * (i % 2) for i in range(n)),
                tuple(4 - 2 * (i % 2) for i in range(n)),
            ],
            [(1, 1), (1, 2)],
            (0, 2),
        ):
            for masks in [
                (3,) * n,
                (1,) + (3,) * (n - 1),
                (2,) + (3,) * (n - 1),
                (3,) * (n - 1) + (1,),
                (3,) * (n - 1) + (2,),
                tuple(1 + i % 2 for i in range(n)),
                (3,) * (n - 1) + (0,),
            ]:
                yield Job(costs, arcs, speed, masks, now)

    # Explicit insertion probes beyond the 1,092-case Cartesian grid.
    yield Job(
        (2, 2, 2, 4, 2),
        ((0, 1, 3), (0, 2, 3), (1, 3, 3), (2, 4, 3), (3, 4, 3)),
        masks=(1, 1, 2, 2, 1),
    )
    yield Job(
        (2, 32, 8, 2, 16, 8),
        (
            (0, 1, 3),
            (0, 2, 9),
            (1, 3, 9),
            (1, 5, 3),
            (2, 3, 3),
            (2, 4, 6),
            (2, 5, 9),
            (3, 5, 6),
            (4, 5, 3),
        ),
        masks=(3,) * 6,
    )


def instance(j):
    from saga import Network, TaskGraph, Schedule, ScheduledTask

    links = [("0", "1", 1)]
    if j.finite_local:
        links.extend([("0", "0", 1), ("1", "1", 1)])
    net = Network.create([(str(i), speed) for i, speed in enumerate(j.speed)], links)
    g = TaskGraph.create(
        [(str(i), cost) for i, cost in enumerate(j.cost)],
        [(str(a), str(b), d) for a, b, d in j.edges],
    )
    constraints = {
        str(i): {str(p) for p in range(2) if j.allowed(i, p)}
        for i, mask in enumerate(j.masks)
        if mask != 3
    }
    sched = Schedule(g, net, node_constraints=constraints or None)
    if j.prefix:
        sched.add_task(ScheduledTask(name="0", node="0", start=0, end=j.cost[0] / j.speed[0]))
    return net, g, sched


def observe(sched, nodes):
    """Retain ordered timelines. Never cast a start or finish to an integer."""
    if set(sched.mapping) != set(map(str, nodes)):
        raise ValueError("wrong processor set")
    output = []
    for p in nodes:
        timeline = sched.mapping[str(p)]
        if any(t.node != str(p) or str(int(t.name)) != t.name for t in timeline):
            raise ValueError("inconsistent identity")
        output.append(
            dict(
                node=p, tasks=[dict(task=int(t.name), start=t.start, stop=t.end) for t in timeline]
            )
        )
    return output


def violations(j, schedule):
    """A mathematical predicate independent of the scheduler and Lean implementations."""
    assigned = {}
    problems = set()
    if sorted(row["node"] for row in schedule) != [0, 1]:
        return ["processors"]
    for row in schedule:
        p = row["node"]
        last = 0
        for booking in row["tasks"]:
            k, a, b = booking["task"], booking["start"], booking["stop"]
            if k not in range(len(j.cost)):
                problems.add("unknown")
                continue
            if k in assigned:
                problems.add("duplicate")
            assigned[k] = (p, a, b)
            if not (isfinite(a) and isfinite(b)):
                problems.add("nonfinite")
            if not j.allowed(k, p):
                problems.add("eligibility")
            if j.prefix and k == 0:
                if (p, a, b) != (0, 0, j.cost[0] / j.speed[0]):
                    problems.add("prefix")
            elif a < j.now:
                problems.add("release")
            if a < last:
                problems.add("overlap")
            if b - a != j.cost[k] / j.speed[p]:
                problems.add("duration")
            last = b
    if set(assigned) != set(range(len(j.cost))):
        problems.add("missing")
    for s, t, size in j.edges:
        if s in assigned and t in assigned:
            if (
                assigned[s][2] + (size if j.finite_local or assigned[s][0] != assigned[t][0] else 0)
                > assigned[t][1]
            ):
                problems.add("precedence")
    return sorted(problems)


def payload(j, nodes, topo, patched):
    """Means scaled by six, for two nodes and three links (two infinite self-links)."""
    if j.finite_local or j.prefix:
        raise ValueError("Only fresh DAGs with free local transfers enter the Lean adapter")
    ts = range(len(j.cost))
    edge = {(s, t): d for s, t, d in j.edges}
    duration = [[c // v for v in j.speed] for c in j.cost]
    if any(c % v for v in j.speed for c in j.cost):
        raise ValueError("non-integral job")
    return dict(
        tasks=topo,
        nodes=nodes,
        now=j.now,
        patched=patched,
        allowed=[[j.allowed(t, p) for p in range(2)] for t in ts],
        parents=[[s for s in ts if (s, t) in edge] for t in ts],
        duration=duration,
        weight=[3 * sum(row) for row in duration],
        comm=[[2 * edge.get((s, t), 0) for t in ts] for s in ts],
        delay=[
            [
                [[edge.get((s, t), 0) if i != k else 0 for k in range(2)] for i in range(2)]
                for t in ts
            ]
            for s in ts
        ],
    )


def ideal(j, nodes, topo):
    """Recompute ranks. Enumerate integer slots at each step in this order."""
    if j.finite_local or j.prefix:
        raise ValueError("Only fresh DAGs with free local transfers enter the HEFT oracle")
    rank = {}
    for k in reversed(range(len(j.cost))):
        work = sum(j.cost[k] // s for s in j.speed) / 2
        rank[k] = work + max((rank[t] + d / 3 for s, t, d in j.edges if s == k), default=0)
    order = sorted(topo, key=lambda k: -rank[k])
    busy = {p: [] for p in nodes}
    placed = {}
    insertions = 0
    for t in order:
        offers = []
        for p in nodes:
            if not j.allowed(t, p):
                continue
            duration = j.cost[t] // j.speed[p]
            release = max(
                [j.now]
                + [placed[s][1] + (d if placed[s][0] != p else 0) for s, k, d in j.edges if k == t]
            )
            for a in range(release, max([release] + [b["stop"] for b in busy[p]]) + 1):
                if all(a + duration <= b["start"] or b["stop"] <= a for b in busy[p]):
                    offers.append((p, a, a + duration))
                    break
        if not offers:
            break
        p, a, b = min(offers, key=lambda bid: bid[2])
        insertions += int(any(x["start"] >= b for x in busy[p]))
        busy[p].append(dict(task=t, start=a, stop=b))
        busy[p].sort(key=lambda x: x["start"])
        placed[t] = (p, b)
    return dict(
        order=order,
        schedule=[dict(node=p, tasks=busy[p]) for p in nodes],
        failed=len(placed) != len(j.cost),
        offender=None,
    ), insertions


def save(name, x):
    OUT.mkdir(parents=True, exist_ok=True)
    (OUT / name).write_text(json.dumps(x, sort_keys=True, indent=2, allow_nan=False) + "\n")


def verify(name, x, check):
    save(name, x)
    if check and json.loads((ART / name).read_text()) != json.loads((OUT / name).read_text()):
        raise AssertionError(f"changed results: {OUT / name}")


@contextmanager
def measure():
    import psutil

    proc = psutil.Process()
    stop = threading.Event()
    metrics = {"peak_rss_mib": 0.0}

    def sample():
        while True:
            total = 0
            for child in [proc, *proc.children(recursive=True)]:
                try:
                    total += child.memory_info().rss
                except psutil.Error:
                    pass
            metrics["peak_rss_mib"] = max(round(total / 2**20, 2), metrics["peak_rss_mib"])
            if stop.wait(0.01):
                return

    start = time.perf_counter()
    thread = threading.Thread(target=sample, daemon=True)
    thread.start()
    try:
        yield metrics
    finally:
        stop.set()
        thread.join()
        metrics["seconds"] = round(time.perf_counter() - start, 3)


@contextmanager
def lean_stream(main):
    """One process per pin. Diagnostics on stdout are errors, not skipped results."""
    with subprocess.Popen(
        ["lean", "-j1", "--run", main],
        env={**os.environ, "LEAN_PATH": str(ROOT / ".lake/build/lib/lean")},
        cwd=ROOT,
        stdin=subprocess.PIPE,
        stdout=subprocess.PIPE,
        text=True,
    ) as proc:

        def call(request):
            proc.stdin.write(json.dumps(request) + "\n")
            proc.stdin.flush()
            line = proc.stdout.readline()
            if not line.startswith("{"):
                raise RuntimeError(f"{main} failed: {line}")
            return json.loads(line)

        try:
            yield call
        finally:
            proc.stdin.close()
            if proc.wait(timeout=30):
                raise RuntimeError(main)


def full_case(j, lean):
    from saga import ConstraintViolation
    from saga.schedulers.heft import HeftScheduler, heft_rank_sort

    net, g, state = instance(j)
    topo = [int(t.name) for t in g.topological_sort()]
    nodes = [int(p.name) for p in net.nodes]
    target = lean(payload(j, nodes, topo, PATCHED))
    expected, gaps = ideal(j, nodes, topo)
    order = list(map(int, heft_rank_sort(net, g)))
    failure = False
    offender = None
    try:
        returned = HeftScheduler().schedule(net, g, state, float(j.now))
        if returned is not state:
            raise AssertionError("HEFT replaced input schedule")
    except ConstraintViolation as exc:
        failure = True
        if not PATCHED:
            offender = int(re.search(r"cannot run on node (\d+)", str(exc))[1])
    observed = dict(order=order, schedule=observe(state, nodes), failed=failure, offender=offender)
    return dict(
        job=asdict(j),
        topo=topo,
        nodes=nodes,
        python=observed,
        lean=target,
        independent=expected,
        oracle_insertions=gaps,
    )


def optimum(j):
    """Enumerate all task orderings and mappings. Left-shift along each processor's order."""
    if j.prefix:
        raise ValueError("complete fresh schedules only")
    tasks = range(len(j.cost))
    best = float("inf")
    for seq in permutations(tasks):
        if any(seq.index(s) >= seq.index(t) for s, t, _ in j.edges):
            continue
        for targets in product(range(2), repeat=len(seq)):
            if any(not j.allowed(t, targets[t]) for t in tasks):
                continue
            end = {}
            free = [j.now, j.now]
            for t in seq:
                p = targets[t]
                ready = max(
                    [free[p]]
                    + [
                        end[s] + d * (j.finite_local or targets[s] != p)
                        for s, k, d in j.edges
                        if t == k
                    ]
                )
                end[t] = free[p] = ready + j.cost[t] / j.speed[p]
            best = min(best, max(free))
    return best


def diamond(lean):
    """One post-hoc example. Excluded from the Cartesian sweep and coverage rates."""
    job = Job((2, 2, 10, 2), ((0, 1, 3), (0, 2, 3), (1, 3, 3), (2, 3, 3)))
    row = full_case(job, lean)
    alternative = [
        dict(
            node=p,
            tasks=[
                dict(task=t, start=a, stop=b)
                for t, a, b in [(0, 0, 1), (2, 1, 6), (1, 6, 7), (3, 7, 8)]
            ]
            if p == 1
            else [],
        )
        for p in row["nodes"]
    ]

    def span(rows):
        return max(t["stop"] for r in rows for t in r["tasks"])

    if not (row["python"] == row["lean"] == row["independent"] and not row["python"]["failed"]):
        raise AssertionError("diamond drift")
    actual = row["python"]["schedule"]
    if violations(job, actual) or violations(job, alternative):
        raise AssertionError("infeasible witness")
    if span(actual) != 10 or not span(alternative) == optimum(job) == 8:
        raise AssertionError("makespan drift")
    return dict(run=row, alternative=alternative, heft=span(actual), optimum=span(alternative))


def replay(check):
    check_source()
    tag = "pr75" if PATCHED else "base"
    counts = Counter()
    examples = {}
    with measure() as cost, lean_stream("WholeMain.lean") as runner:
        for job in grid():
            row = full_case(job, runner)
            py = row["python"]
            ref = row["independent"]
            placements = sum(len(p["tasks"]) for p in py["schedule"])
            counts["graphs"] += 1
            counts["successful_gap_insertions"] += (
                row["oracle_insertions"] if not py["failed"] else 0
            )
            counts["assignments"] += placements
            counts["failures_with_prefix"] += int(py["failed"] and placements > 0)
            counts["complete"] += int(not py["failed"])
            counts["rank_agreement"] += int(py["order"] == ref["order"])
            counts["lean_agreement"] += int(py == row["lean"])
            counts["feasible"] += int(not ref["failed"])
            counts["feasible_aborted"] += int(py["failed"] and not ref["failed"])
            counts["oracle_agreement"] += int(py == ref)
            if not py["failed"]:
                issues = violations(job, py["schedule"])
                if issues:
                    raise AssertionError((issues, row))
            if ref["failed"] != (0 in job.masks):
                raise AssertionError("oracle failed on a feasible graph")
            if py != row["lean"] or py["order"] != ref["order"]:
                save(tag + "-mismatch.json", row)
                raise AssertionError(f"{tag} execution mismatch. See {OUT}")
            if PATCHED and py != ref:
                save(tag + "-oracle.json", row)
                raise AssertionError("patched HEFT vs minimum")
            if not PATCHED and py["failed"] != any(x != 3 for x in job.masks):
                raise AssertionError("original eligibility characterization")
            if not py["failed"] and py != ref:
                raise AssertionError("suboptimal success")
            if py["failed"] and not ref["failed"]:
                examples.setdefault("lost_prefix" if placements else "lost_first", row)
            elif ref["failed"]:
                examples.setdefault("impossible", row)
            elif row["oracle_insertions"]:
                examples.setdefault("inserted", row)
            elif len(job.cost) >= 4 and len(job.edges) == 4 and (0, 2, 3) in job.edges:
                examples.setdefault("branching", row)
        for record in examples.values():
            if full_case(Job(**record["job"]), runner) != record:
                raise AssertionError("unstable trace")
        witness = diamond(runner)
    verify(tag + "-diamond.json", witness, check)
    verify(
        tag + ".json",
        dict(
            revision=LOCK["pr75"]["revision"] if PATCHED else LOCK["ANRGUSC/saga"],
            counts=counts,
            examples=examples,
        ),
        check,
    )
    save(tag + "-resources.json", cost)
    print(tag, dict(counts), cost)


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--check", action="store_true")
    p.add_argument("--worker", action="store_true", help=argparse.SUPPRESS)
    args = p.parse_args()
    if args.worker:
        replay(args.check)
        return
    for tag in ("base", "pr75"):
        subprocess.run(
            [
                sys.executable,
                "-m",
                "pythonlean.dags",
                "--worker",
                *(["--check"] if args.check else []),
            ],
            env={**os.environ, "PYTHONHASHSEED": "0", "SAGA_REVISION": tag},
            cwd=ROOT,
            check=True,
        )


if __name__ == "__main__":
    main()
