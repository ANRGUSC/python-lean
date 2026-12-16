# HEFT processor selection, one decision at a time

**Finding.** Existence of a feasible processor is insufficient in [SAGA 5b20e8d](https://github.com/ANRGUSC/saga/tree/5b20e8d31aec029b0a4d785b8d55d49d9444ea13). A task restricted to one of two idle processors fails before any assignment is committed. HEFT scans all processors and the availability helper raises on the forbidden one.

For the PR comparison, additional schedulers and the 120-routine study see the [new results](benchmark.md). This page preserves the original experiment and original timings.

## Evidence levels

| Level | What we established |
| --- | --- |
| Closed in Lean | Generated translation equivalences, including equality of complete modeled observations, and a constructive two-processor counterexample. The refutation requires no application hypotheses. [22 audited declarations](../artifacts/axioms.txt) use at most Lean's standard axioms. |
| Conditional theorem | For arbitrary finite, valid snapshots in the [exact-time model](semantics.md), optimal assignment holds exactly when every processor is eligible. This includes an earliest-start proof, ties and ordered schedule updates. All hypotheses are explicit. |
| Bounded executions | The actual SAGA method and compiled Lean agreed in all 6,736 in-domain cases. A separate, out-of-domain run exhibits a rounding discrepancy. |
| CPython foundation | The link to CPython rests on the source projection and specified external behavior. No closed theorem identifies the Python interpreter with our source semantics. |

These levels describe the strength of the claim. The conditional theorem itself has a kernel-checked proof. An implication with explicit input hypotheses differs from a certificate of an arbitrary execution in the CPython runtime.

## Three replays

| Input | Result | Evidence |
| --- | --- | --- |
| Two idle unit-speed processors, unit job, eligible processor visited first | A feasible finish at 1 is found, then the forbidden processor aborts the scan. Nothing is written. | [Eligible first](../artifacts/traces/eligible-first.json) |
| Same speeds and job, forbidden processor visited first | The first query raises before the eligible processor is examined. | [Forbidden first](../artifacts/traces/forbidden-first.json) |
| One eligible processor, unit job released at 9,007,199,254,740,992 | Binary64 rounds the finish down to the release. Subtracting the duration gives a stored start of 9,007,199,254,740,991. Exact Lean starts at the release and finishes one tick later. | [Rounding](../artifacts/traces/rounding.json) |

The first two cases exchange the permission bits while keeping the observed iteration order. This isolates the two control paths. The [first Stateright violation](../artifacts/traces/placement.json) also records the action sequence for an unmodified cost-2 case. To reproduce after setup, run `make replay`. With a different Python hash seed the frozen-set order may differ.

A possible upstream change is to filter forbidden nodes before querying availability, retain strict improvement, and specify the no-eligible-node error explicitly. Such a change would require a new source pin and a revised proof. This project leaves SAGA untouched.

## Bounded protocol

[Stateright Frontends](https://github.com/ANRGUSC/stateright-frontends/tree/94417d7d7a6c2ba6d3488f12ac5584562983e4d9) drives a finite graph with three actions. Select processor count, instantiate an input, then execute both implementations. The state key retains the complete observation. A violation is replayed through the transition function, which reruns both programs. Separate invariants examine assignment including times, exception class and offender, and every processor's ordered task list. The [checker](../pythonlean/check.py) saves the first violating trace for each invariant and rejects incomplete exploration or unexpected verdicts. Terminal stutters count as edges.

| Family | Exhaustive choices within the family | Cases |
| --- | --- | ---: |
| One processor | Two speeds, five calendars, two masks, three releases | 60 |
| Two processors | Two speeds and five calendars per processor, four masks, three releases | 1,200 |
| Three processors | Two speeds and three calendars per processor, eight masks, three releases | 5,184 |
| Parent arrivals | Two processors, two speeds and three nonempty calendars each, four masks, two releases | 288 |
| Controls | Empty network, already placed task, both orders of the minimal mixed-permission witness | 4 |
| **Total** | **13,477 states, 20,212 edges, depth 3** | **6,736** |

The main product uses cost 2, speeds 1 and 2, releases 0, 1 and 2 and every permission mask. The calendars in order are empty, [0,1), [2,3), [0,1) plus [2,3), and [0,1) plus [3,4). Three-processor cases use the first three. The parent family uses the second, third and fifth, releases 0 and 2 and a dependency from each prior task. Unit-size transfers take one tick across processors, zero locally. Every other task is already scheduled, so one call exercises one decision. [Instance construction and oracle](../pythonlean/instances.py).

The independent oracle enumerates starts from the release and latest arrival through the guaranteed free tail, checks every interval, and takes the first minimum in the observed processor order. Lean receives durations, transfers and calendars, never CPython scores or choices. The oracle shares the normalized inputs, so an adapter error can still affect both. These are enumerated small cases with no claim about the frequency of failures in production.

| Outcome | Count |
| --- | ---: |
| Successful unrestricted assignments, all optimal | 1,050 |
| Of these, tied minima | 477 |
| Mixed eligibility, feasible yet aborted | 4,634 |
| All forbidden, aborted | 1,050 |
| Empty iterator or skip | 2 |
| Mismatches in choices / exceptions / schedules | 0 / 0 / 0 |

6,481 cases had prior bookings. CPython line coverage used local LINE events and distinct line numbers in the corresponding code object excluding the definition line. It reached 28/28 lines of `HeftScheduler.schedule`, 28/35 of `get_earliest_start_time` and 11/21 of `add_task`. The [summary](../artifacts/summary.json) lists missed lines and separate rounding results. Line execution is neither branch coverage nor proof coverage. The [negative controls](../tests/test_comparison.py) inject isolated choice, exception and state discrepancies. All three must produce a replayable violation.

## Resources and Nagini

One Linux x86-64 run with CPython 3.13.18 and Lean 4.36.0. [Raw metrics](../artifacts/metrics.json) · [Measurement script](../pythonlean/bench.py)

| Stage | Wall seconds | Peak RSS, MiB |
| --- | ---: | ---: |
| Regeneration check | 0.439 | 35.2 |
| Lean proofs from a clean project build | 6.736 | 1,556.5 |
| Incremental native executable build | 3.379 | 1,035.9 |
| Axiom audit | 0.522 | 856.5 |
| Nine tests including negative controls | 1.687 | 893.0 |
| Bounded comparison including rounding control | 6.044 | 182.1 |
| Four saved replays | 0.480 | 119.0 |
| Nagini annotated argmin | 17.435 | 1,064.2 |

Peak RSS sums resident memory across the command's process tree sampled about every 10 ms. This can double-count shared pages and miss short peaks. Timings exclude setup, dependency builds, authoring and the separate kernel replay. CI uploads its own measurements. Each stage has different work, so these times are unsuitable for a tool speed ranking.

[Nagini 1.3.1](https://pypi.org/project/nagini/1.3.1/) verified the [annotated integer argmin](../comparison/argmin.py) with Silicon. The postcondition requires a valid index no larger in score than any competitor and strictly better than every earlier index. The proof assumes a nonempty list of computed scores. It omits eligibility, time calculation, schedule mutation and translation validation. Invoking Nagini directly on the pinned HEFT module stopped at mypy import analysis of SAGA and CPOP with missing type information in this setup. No direct proof was obtained. Use `make nagini` to rerun the verified comparison.
