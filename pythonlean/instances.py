"""Construct genuine SAGA objects, then observe one decision without patching it."""

from dataclasses import dataclass
from itertools import combinations, product
import re
import warnings

from .sources import PATCHED, check_source

check_source()

from saga import (  # noqa: E402
    Network,
    Schedule,
    ScheduledTask,
    TaskGraph,
    TaskGraphEdge,
    TaskGraphNode,
    ConstraintViolation,
)
from saga.schedulers.heft import HeftScheduler  # noqa: E402

# Empty, occupied prefix, future job, narrow gap, wide gap.
PROFILES = ((), ((0, 1),), ((2, 3),), ((0, 1), (2, 3)), ((0, 1), (3, 4)))


@dataclass(frozen=True)
class Case:
    speeds: tuple[int, ...]
    profiles: tuple[int, ...]
    mask: int
    now: int = 0
    parents: bool = False
    already: bool = False
    cost: int = 2

    @classmethod
    def load(cls, d):
        return cls(**{**d, "speeds": tuple(d["speeds"]), "profiles": tuple(d["profiles"])})


def cases():
    # Exhaustive Cartesian products within each named family.
    for n in (1, 2, 3):
        for speeds, profiles, mask, now in product(
            product((1, 2), repeat=n),
            product(range(5 if n < 3 else 3), repeat=n),
            range(1 << n),
            (0, 1, 2),
        ):
            yield Case(speeds, profiles, mask, now)
    for speeds, profiles, mask, now in product(
        product((1, 2), repeat=2), product((1, 2, 4), repeat=2), range(4), (0, 2)
    ):
        yield Case(speeds, profiles, mask, now, parents=True)
    yield Case((), (), 0)
    yield Case((1,), (0,), 1, already=True)
    yield Case((1, 1), (0, 0), 1, cost=1)
    yield Case((1, 1), (0, 0), 2, cost=1)


# A separately explored *outside-domain* case: 2**53 + 1 rounds down in binary64.
ROUNDING = Case((1,), (0,), 1, now=2**53, cost=1)


def interval(t):
    # Never truncate fractional CPython results. JSON numbers compare numerically.
    return dict(task=int(t.name), start=t.start, stop=t.end)


def instance(c):
    nodes = [(str(i), speed) for i, speed in enumerate(c.speeds)]
    network = Network.create(nodes, [(a, b, 1) for a, b in combinations(dict(nodes), 2)])
    tasks = [TaskGraphNode(name="0", cost=c.cost)]
    edges, mapping = [], {name: [] for name, _ in nodes}
    for (name, speed), profile in zip(nodes, c.profiles, strict=True):
        for start, stop in PROFILES[profile]:
            job = str(len(tasks))
            tasks.append(TaskGraphNode(name=job, cost=(stop - start) * speed))
            mapping[name].append(ScheduledTask(node=name, name=job, start=start, end=stop))
            if c.parents:
                edges.append(TaskGraphEdge(source=job, target="0", size=1))
    if c.already:
        mapping["0"].append(ScheduledTask(node="0", name="0", start=0, end=c.cost))
    # Instantiate the public model directly. TaskGraph.create can add supernodes,
    # which would introduce extra unscheduled tasks in the same call.
    graph = TaskGraph(tasks=frozenset(tasks), dependencies=frozenset(edges))
    allowed = {name for name, _ in nodes if (c.mask >> int(name)) & 1}
    constraints = None if len(allowed) == len(nodes) else {"0": allowed}
    schedule = Schedule(graph, network, mapping=mapping, node_constraints=constraints)
    rows = []
    for node in network.nodes:
        i = int(node.name)
        # Derive durations from the instance integers, independently of SAGA.
        duration, remainder = divmod(c.cost, c.speeds[i])
        if remainder:
            raise ValueError("nonintegral runtime")
        parents = [
            dict(parentEnd=int(t.end), delay=int(name != node.name))
            for name, ts in mapping.items()
            for t in ts
            if c.parents
        ]
        rows.append(
            dict(
                node=i,
                duration=duration,
                parents=parents,
                allowed=node.name in allowed,
                busy=[
                    dict(task=int(t.name), start=int(t.start), stop=int(t.end))
                    for t in mapping[node.name]
                ],
            )
        )
    return network, graph, schedule, dict(now=c.now, rows=rows, already=c.already)


def python_run(c):
    network, graph, schedule, inp = instance(c)
    choice = exc = offender = None
    try:
        with warnings.catch_warnings():
            if not c.speeds:
                warnings.simplefilter("ignore", RuntimeWarning)  # NumPy mean of empty rank list
            returned = HeftScheduler().schedule(network, graph, schedule, float(c.now))
        if returned is not schedule:
            raise AssertionError("scheduler returned a different schedule")
        if not c.already:
            t = schedule.get_scheduled_task("0")
            choice = dict(node=int(t.node), start=t.start, stop=t.end)
    except ConstraintViolation as err:
        exc = type(err).__name__
        offender = None if PATCHED else int(re.search(r"cannot run on node (\d+)", str(err))[1])
    except StopIteration:
        exc = "StopIteration"
    timeline = [
        dict(node=int(n.name), tasks=[interval(t) for t in schedule[n.name]]) for n in network.nodes
    ]
    return inp, dict(choice=choice, exception=exc, offender=offender, schedule=timeline)


def oracle(inp):
    """Enumerate discrete starts through the first guaranteed free tail slot."""
    candidates = []
    for p in inp["rows"]:
        if not p["allowed"] or inp["already"]:
            continue
        first = max([inp["now"]] + [a["parentEnd"] + a["delay"] for a in p["parents"]])
        last = max([first] + [b["stop"] for b in p["busy"]])
        for t in range(first, last + 1):
            end = t + p["duration"]
            if all(end <= b["start"] or b["stop"] <= t for b in p["busy"]):
                candidates.append(dict(node=p["node"], start=t, stop=end))
                break
    return min(candidates, key=lambda c: c["stop"], default=None), candidates
