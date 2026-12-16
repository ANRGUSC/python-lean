"""Differential checking of two more SAGA selectors over the same observed node order."""

from dataclasses import asdict
from itertools import product
from pathlib import Path

import stateright as sr
from .check import PATCHED, dump, lean_process, save
from .instances import Case, instance

if not PATCHED:
    raise RuntimeError("Run with SAGA_REVISION=pr75")
from saga.schedulers.etf import ETFScheduler
from saga.schedulers.peft import select_best_processor


def compare(c, octs, etf, lean):
    net, graph, schedule, inp = instance(c)
    if etf:
        ready = {node.name for node in net.nodes}
        tasks = {str(i): schedule.get_scheduled_task(str(i)) for i in range(1, len(graph.tasks))}
        node, start = ETFScheduler()._get_start_times(tasks, {"0"}, ready, graph, net, c.now)["0"]
        # ETF iterates a set of names, PEFT iterates NetworkNodes.
        rows = {str(p["node"]): p for p in inp["rows"]}
        inp["rows"] = [rows[n] for n in ready]
        stop = start
    else:
        table = {"0": {str(i): x for i, x in enumerate(octs)}}
        n, start, stop = select_best_processor("0", graph, net, table, schedule, c.now)
        node = n.name
    out = lean(dict(task=inp, oct=octs, etf=etf))["pick"]
    return dict(
        python=dict(node=int(node), start=start, stop=stop),
        lean=out,
        case=asdict(c),
        oct=octs,
        etf=etf,
    )


def main():
    results = {}
    with lean_process("selector") as lean:

        def steps(s):
            if s is None:
                for etf in (False, True):
                    for speeds, profiles, now, parents, octs in product(
                        product((1, 2), repeat=2),
                        product((0, 1, 2), repeat=2),
                        (0, 1, 2),
                        (False, True),
                        [(0, 0)] if etf else product((0, 2), repeat=2),
                    ):
                        case = Case(speeds, profiles, 3, now, parents)
                        item = compare(case, octs, etf, lean)
                        results[dump(item)] = item
                        yield dump([asdict(case), octs, etf]), dump(item)

        m = sr.Model([None], steps)
        report = m.check(
            sr.invariant(
                "paired", lambda s: s is None or results[s]["python"] == results[s]["lean"]
            ),
            backend="stateright-tl",
        )
        if not report.complete or report.results[0].verdict != "Verified" or len(results) != 1080:
            raise AssertionError(
                next((r for r in results.values() if r["python"] != r["lean"]), report)
            )
    save(
        Path("results/selectors.json"),
        {
            key: sum(r["etf"] == flag for r in results.values())
            for key, flag in (("ETF", True), ("PEFT", False))
        },
    )


if __name__ == "__main__":
    main()
