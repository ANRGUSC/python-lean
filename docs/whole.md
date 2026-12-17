# Scheduling an entire HEFT graph

[Model](../PyLean/WholeModel.lean) · [Proofs](../PyLean/Whole.lean) · [JSON runner](../WholeMain.lean) · [One-decision semantics](semantics.md) · [Bounded DAG comparisons](dags.md)

## What changes when a graph has many tasks?

A processor that wins one decision changes the time at which each successor sees its inputs. It also occupies an interval that unrelated tasks have to avoid. Verifying each decision against independent snapshots would leave open whether those snapshots could all arise in a single run.

The model starts with a finite DAG in topological order, observed processor order, placement permissions, positive tick durations, per-edge transfer delays, release time and two sets of rank weights. It recomputes upward ranks from the edges. In reverse topological order each task receives its mean computation cost plus the maximum of its successors' ranks plus the corresponding mean communication costs. A leaf has no communication term. Mean costs must already be scaled to nonnegative integers with one common positive factor. Their role is distinct from the actual processor durations and pair-specific transfer delays used in placement.

A stable sort by descending rank gives the effect of SAGA's descending rank with reverse-topological index as second key. The proof only needs strict rank descent along edges, permitting arbitrary ties between unrelated tasks. Each visit skips a previously placed task or constructs a fresh one-decision input from its own ledger. In particular the input contains no Python-computed start, rank, winner, or post-state. The ledger keeps the true task ID and all three fields of a choice. Each processor's calendar is a sequence of ordered insertions from this ledger.

## Statements and strength

* **Closed in the model.** `original_preserves` and `patched_preserves` substitute the existing certified decision procedure into the outer loop, even for failure paths. This is substitution into shared loop semantics. Rank computation and ledger handling are shared by both sides. The model records failure and the offending node when available, omitting message text, traceback and distinct exception classes for malformed networks.
* **Graph conditions.** `WellFormed` checks the topological list contract, no self-edges or missing parents, distinct task and node names, positive computation weights and durations, and at least one eligible processor per task. A finite ordered calendar has a free tail, so an eligible processor suffices. No premise supplies a feasible start, a sorted rank output, success of the algorithm or optimality of a result.
* **Rank order.** `rank_edge` proves strict descent on each edge by induction on the graph order. The maximum in the parent's rank includes the child's rank plus nonnegative communication. The positive computation term gives strict inequality. The sorting proof and coverage invariant put every parent in the ledger before its child's placement.
* **Complete placement under these conditions.** `patched_complete` handles an arbitrary safe initial ledger and `from_empty` an empty one. Every task occurs once, no extraneous tasks appear, every selected processor is permitted, actual durations are respected, each edge has enough transfer time and all calendars remain ordered and nonoverlapping. Every new choice honors the release and minimizes finish over all processors and feasible starts in its own pre-state. Existing placements may precede the new release and need no optimality assumption. The proof preserves them. Minimizing each finish gives no approximation bound or optimal makespan.
* **Exactly when the original succeeds.** Given the same well-formed graph and safe initial schedule, `original_boundary` proves the original loop avoids failure if and only if **every unplaced task is eligible on every processor**. Already scheduled tasks are exempt. Under this condition `original_complete` transfers the complete placement guarantees. On a two-task chain, `chain_original` proves a partial write followed by failure. The PR puts the child on processor 1 at ticks 3–4 after the parent completes at tick 1 and the two-tick transfer finishes.
* **Ordering and units.** `stable_ties` preserves topological order within equal ranks. `scores_scale` and `order_scale` prove that multiplying rank weights by one common positive integer multiplies every score and leaves the order unchanged.
* **Schedule writes.** `named_write` binds the one-step placeholder for the newly inserted task to its actual ID. It identifies the reconstructed calendars with the abstract Python bisect write. Old tasks, including an earlier task with ID zero, keep their identity. The theorem `calendar_iff` relates each interval in a processor calendar to a matching ledger entry in both directions. `Greedy.retains` proves preservation of every supplied entry.

## How the loop induction works

The induction carries four facts. The partial ledger is safe. Every graph task is already present or remains on the agenda. Remaining tasks appear in nonincreasing rank order. The current ledger extends the initial ledger through locally optimal additions. If the head is already present, skipping it preserves all four facts. Otherwise every parent has strictly higher rank, so it cannot be in the suffix and must already be present.

Each row is reconstructed from its processor's ledger entries and actual parent completion times. The proof of `progress` obtains an allowed processor, applies the gap theorem and invokes `Patched.target_minimum`. The chosen feasible slot yields duration, eligibility, release and precedence, with the original transfers evaluated on the already placed parents. Inserting the named interval into the winning calendar preserves order and nonoverlap. The other calendars do not change. Emptying the agenda proves complete coverage. Structural recursion on the agenda provides termination without a user-selected iteration cutoff.

## What remains external?

The PR #75 model uses the one-decision semantics for [the pinned source](https://github.com/ANRGUSC/saga/tree/e48e9aef4064147afcd5777f4fd99821eca8a434). The graph adapter, extraction of rank weights from costs and speeds, trusted topological sort, correspondence to Python's stable sort, cached graph lookups, partial schedule construction, and object-level effects still require validation. Calendar keys and observation boundaries follow the [single-decision assumptions](semantics.md). Arithmetic on costs, times, sums, means, and comparisons must agree with exact operations, with no infinities or NaN in the modeled values. A finite binary64 comparison may collapse unequal ranks, and a rounding decision can change whether a gap fits. The theorem does not license those extensions.

## Replay

With the pinned Lean toolchain run `lake build PyLean.Whole` and then `lake env lean --run WholeMain.lean`. The latter reads one JSON object per line. IDs index zero-based tables. All actual durations, delays and release times share a tick unit. Rank weights may use another unit common to computation and communication. `delay` is indexed by parent task, child task, source node, destination node. `comm` is indexed by parent then child. Each parent must appear earlier in the topological task list. This wire format starts empty.

```json
{"tasks":[0,1],"nodes":[0],"allowed":[[true],[true]],"duration":[[1],[2]],"parents":[[],[0]],"delay":[[[],[[0]]]],"weight":[1,2],"comm":[[0,0]],"now":1,"patched":true}
```

The expected order is 0, 1. Task 0 occupies [1,2) and task 1 occupies [2,4). Users can set `patched` to false to replay the original eligibility behavior. Malformed graphs or missing table entries cause an adapter error before the model runs. The wire checker permits an empty eligibility set to exercise the failure path outside the completeness theorem.


## Composing five further SAGA models

The [dispatch module](../PyLean/DispatchWhole.lean) separates a scheduler's objective from preservation of the calendar. The shared lemma `Whole.extend_safe` uses only readiness, processor membership, a fresh task name, duration equality and feasibility. HEFT obtains those facts from its minimum-finish theorem. The other five models obtain them from a different relation, legal append at the end of a processor's calendar. We prove that any such append also satisfies the shared feasibility condition. An earlier idle gap may still be better.

The theorem `Dispatch.compose` turns a local contract for an arbitrary selector into safety, success, exact task coverage and a history of optimal append decisions for the complete loop from an empty schedule. The induction consumes topological order and the ledger invariant. It requires the contract only for safe ledgers and known graph tasks. The application `Dispatch.complete` discharges the selector premise using the scan minimum theorem. The equality of the scan and the compiled reduction transfers the conclusion to `Dispatch.compiled_complete`. This holds for arbitrary finite well-formed graphs under the explicit assumptions below, with no bound on the number of tasks or placements.

| Model | Quantity minimized among legal appends | Sufficient eligibility hypothesis |
|---|---|---|
| MCT | Completion time | All processors allowed for each task |
| MST, unclustered | Start time | All processors allowed for each task |
| MET | Execution duration | All processors allowed for each task |
| OLB | Processor availability before waiting for parents | All processors allowed for each task |
| FastestNode | Execution duration on eligible processors | At least one allowed processor for each task |

These hypotheses for the four unfiltered scans are sufficient. They are not necessary conditions for individual graphs. In the kernel-checked example `unfiltered_counterexample`, the processors tie for the only task, the first is forbidden and the second can run it immediately. All four unfiltered models abort with empty schedules. FastestNode runs the task on the second processor from time zero to one. The witness has its own well-formedness proof.

The correspondence to SAGA assumes ordered ready tasks, exact nonnegative timing, positive work, appropriate duration and speed ordering, compatible iteration and tie order, and the [documented modes](dags.md). SAGA's graph and class machinery is still outside the translation proof. The 390 replayed Python calls remain bounded evidence. In particular this result does not claim optimal makespan, arbitrary insertion, resumption or complete Python-level verification of these classes.
