# What a certificate means

A [certificate](../PyLean/Core.lean) contains two functions on the same inputs and a proof of equality for every input. The output type fixes exactly what an observer can see. Its `transfer` theorem transports any predicate of the input and observation from the target to the source. Termination follows from structural recursion over finite inputs and total primitives.

The kernel checks the equations **after** projection to Lean. Source selection, parsing and the interpretation of the external operations below are a separate trust boundary. The [source lock](../sources.json) and [differential checks](experiment.md) make mismatches observable but cannot close that boundary.

## One HEFT decision

The [source method](https://github.com/ANRGUSC/saga/blob/5b20e8d31aec029b0a4d785b8d55d49d9444ea13/src/saga/schedulers/heft.py#L61-L90) has already obtained an iteration order and a schedule. The input represents one visit of the outer loop. Task 0 denotes the current task. The ordered list of rows is the sequence obtained from the actual frozen set. A row carries its processor ID, permission bit, duration, parent end times with transfer delays and existing intervals. Neither the time to start nor the winning processor is an input.

The [observation](../PyLean/Schedule.lean) contains the selected processor, start and finish, the exception class and offending processor when applicable, and the complete ordered list of tasks and intervals on each processor. A skip returns no choice and the original mapping. An empty iterator produces `StopIteration`. Each forbidden query throws `ConstraintViolation` immediately. A successful decision writes exactly one new interval on a uniquely named processor.

| Source operation | Explicit source semantics | Lean target and validation |
| --- | --- | --- |
| Eligibility and query | Test the permission bit before evaluating any score. Model the exception by the processor ID. | [Generated query proof](../PyLean/Generated.lean) |
| Dependencies | Left fold of maximum starting at the current moment, adding each parent end and transfer time. | Right recursion and [release_eq](../PyLean/Slots.lean) |
| Insertion time | First gap, two adjacent-pair guards with early return, then append. The locked call passes `append_only=False`. | A single guard using the previous interval end. [between_eq and start_eq](../PyLean/Slots.lean) |
| Strict improvement | `None` denotes positive infinity before the first finite bid. Retain the incumbent on a tie and stop on the first exception. | A suffix reduction prefers the left element on equality. [Scan.preserves](../PyLean/Core.lean) quantifies over arbitrary incumbents. |
| Reconstruct start | Subtract the same duration from the winning finish. Stable fields and exact arithmetic allow the pure subtraction to move into each successful query. | Keep the original start. [query_preserves](../PyLean/Generated.lean) uses cancellation. |
| Schedule write | The abstract contract of `bisect_left` splits the sorted list before the first key at least as large as the new (start, end) pair. | Recursive insertion. [insert_preserves](../PyLean/Schedule.lean) proves equality and [poststate_ordered](../PyLean/Update.lean) rules out an overlap on valid inputs. |

The source generator uses [PastaLean's frontend](extend.md) to emit arrival arithmetic, gap tests, early-return expressions, finish and start expressions. The specialization rules for iteration, the schedule data structure, library calls and the target algorithm are hand-written. A full-file SHA-256 check and structural guards reject changed sources. The source-to-Lean projection itself has no compiler-correctness theorem.

## Independent application specification

An interval is half-open. For each processor p, a proposed start t is feasible exactly when the processor is eligible, t is at least the supplied release and every parent arrival, and each old interval ends by t or starts no earlier than t plus the duration. Durations are fixed per processor. [Feasible](../PyLean/Types.lean) contains no call to an earliest-start implementation.

[slot_least](../PyLean/Slots.lean) establishes feasibility and a lower bound on every competing start. If the earliest candidate cannot fit before the next booking, any later feasible candidate must start after that booking. Induction then applies to the suffix. [Scan.minimum](../PyLean/Core.lean) supplies an attained minimum of the resulting bids. [Optimal](../PyLean/Correctness.lean) quantifies over every processor and every feasible start and also specifies the committed mapping. The proof transfers through `decisionCertificate`. A separate induction proves any forbidden processor forces failure. Together they give the exact eligibility condition.

## From model to CPython

The equality of modeled observations applies to arbitrary inputs of the model. The optimality theorem uses `Valid` and `Unrestricted`. Interpreting either result as a statement about the running Python method additionally requires the following.

* The input object graph is consistent. IDs uniquely represent nodes and tasks. Mapping, task lookup, eligibility sets, cached graph lookups and load state agree. The pending task is absent for a fresh decision, and all parents have already been placed. Prior intervals are ordered and nonoverlapping. Successors impose no additional constraints.
* All required edges and objects exist. Costs, speeds, releases, transfers, durations and times give nonnegative integer ticks with positive durations. Self transfers can use SAGA's infinite-speed self-link with zero delay. Quotients and all intermediate sums, comparisons and subtractions coincide with exact tick arithmetic. A sufficient small domain uses exactly represented integers, exact divisions and intermediate integers up to 2⁵³. Positive overflow, NaN, negative times, zero rates and rounding-sensitive examples are excluded. The [rounding witness](../artifacts/traces/rounding.json) deliberately breaks this assumption.
* The network iteration order is stable during the call. Graph accessors, numeric operations and getters are pure and terminate. The constructor, insertion, task lookup and load bookkeeping satisfy their ordinary contracts without additional exceptions. The experiment exercises these calls in real SAGA. Private caches, aggregate loads, object identity beyond returning the supplied schedule, printed warnings, exception text, tracebacks and intermediate writes are outside the observation.
* There is no reentrant mutation, alias between distinct processor lists, user-defined operator dispatch, concurrency or resource exhaustion. The model does not cover arbitrary subclasses, invalid schedules, missing-parent errors, failures after partial mutation, general Python exceptions or a divergent call.
* The experiment uses three byte-checked SAGA modules. It skips the unrelated scheduler-package import aggregator. It invokes the original ranking and scheduling methods with at most one pending task. Neither ranking correctness, the whole scheduling loop, general DAG scheduling nor a makespan approximation bound follows from the proof.

The [axiom audit](../artifacts/axioms.txt) accepts only Lean's standard `propext`, `Classical.choice` and `Quot.sound`. It rejects placeholders, user axioms and native-decision shortcuts. Compiled execution additionally trusts the Lean compiler, runtime and JSON codec. Replay depends on the CPython adapter, dependencies, oracle and Stateright-TL. These components are outside the kernel proofs.
