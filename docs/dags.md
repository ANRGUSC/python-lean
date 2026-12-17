# Complete schedules on small graphs

[Whole-loop theorem](whole.md) · [HEFT adapter](../pythonlean/dags.py) · [Dispatcher](../PyLean/DagPolicy.lean) · [24-scheduler driver](../pythonlean/dags_suite.py)

## What runs

[Original HEFT](https://github.com/ANRGUSC/saga/tree/5b20e8d31aec029b0a4d785b8d55d49d9444ea13) and [SAGA PR 75](https://github.com/ANRGUSC/saga/tree/e48e9aef4064147afcd5777f4fd99821eca8a434) run in separate Python processes. Each call schedules the entire graph, including task ranking. A Lean process receives the same initial data, computes ranks and runs its own placement loop. The only iteration orders shared are the original processor sequence and a topological traversal used to resolve rank ties. No Python rank, start, winning node or output calendar goes into Lean.

The grid covers every increasing edge set on two to four labelled tasks with a unique source and sink (13 shapes). Each edge carries three units. For each shape there are three vectors of costs (constant two, alternating two and four, or alternating four and two), two speed profiles, two releases and seven eligibility patterns. Two further probes exercise actual insertion ahead of an existing booking. These deliberately selected probes are reported alongside the 1,092 grid instances and are separate from the 6,736 one-step instances. One probe forces an earlier booking through eligibility. The other uses six tasks and heterogeneous message sizes. All cases use two processors and initially empty calendars.

Each processor has a zero-delay self transfer. The undirected network has one remote link with unit bandwidth and two self links, which both contribute zeros to SAGA's average. Work and edge means in the rank recursion scale by six so that all Lean weights are integers. An independent Python oracle computes the recurrence by decreasing numeric label and searches all integer start times from the release and latest arrival through the free tail for each eligible processor. It compares minimum finishes at every placement in its own schedule. The harness checks the observed rank order, entire ordered final schedule or committed prefix, failure flag and offending processor where applicable. The only admissible Python scheduler exception in this experiment is ConstraintViolation. A separate validity predicate checks uniqueness, coverage, assignment, durations, resource exclusion and parent arrivals. Final-state equality does not establish equality of intermediate callbacks, exception text or private caches.

## Other SAGA schedulers

The second experiment imports all 24 top-level exports of the unchanged [scheduler package](https://github.com/ANRGUSC/saga/blob/e48e9aef4064147afcd5777f4fd99821eca8a434/src/saga/schedulers/__init__.py). It uses a clean checkout and a dedicated interpreter to avoid mixing optional solver dependencies with Nagini. Each scheduler runs 13 shapes × two cost vectors × four input profiles, with processors of speed one and two. Hybrid combines HEFT and CPOP, SMT uses Z3, and the driver resets both standard and NumPy random seeds before each call.

| Profile | Property in addition to complete schedule validity |
|---|---|
| plain | Compare the makespan with a separately enumerated optimum. This is descriptive for heuristics. |
| release | Every task starts at or after tick two. |
| pinned | Only the slower processor may run the sink. |
| resume | The source is preassigned to the slower processor. Preserve its interval exactly. |

The validator compares actual output against the original input parameters, even if the scheduler discards the passed schedule. A one-second wall budget per call (30 seconds for SMT) interrupts blocking calls. A timeout means insufficient progress within that budget. These are **property probes**. Some algorithms explicitly ignore optional parameters, particularly SMT for incremental scheduling and release. A violation need not contradict a published contract. The test families measure neither defect rates nor deployment frequencies.

For the fresh unconstrained cases, enumerate all topological orders and assignments to processors. For each, schedule each task at the earliest time following the previous task on that processor and all dependency arrivals. This is sufficient for the finite optimum because an actual schedule with positive durations induces an acyclic order from dependencies and processor orders. Left-shifting within that order cannot increase its makespan. This enumerator is independently implemented Python. Its completeness argument has not been formalized in Lean.

## Proof scope for five policies

The [dispatch proofs](../PyLean/DagPolicy.lean) compare an imperative strict-improvement scan with a suffix reduction, then lift the equality through the list of tasks. The separate minimum theorem quantifies over all legal **append** times. It assumes ordered calendars and a nonempty candidate set with all candidates eligible. Candidate filtering takes place before selection for FastestNode. MET minimizes execution duration, MCT minimizes completion, MST minimizes start time and OLB minimizes processor availability before waiting for parents. FastestNode minimizes duration among eligible nodes, equivalent to maximizing speed for the positive work and exact durations in these tests. MST uses its default unclustered mode. Tie order follows network iteration.

The independent Lean driver checks these five schedulers on plain, release and pinned inputs. [All 390 observations agree](../artifacts/dags/policies.json), including 304 successful schedules and 86 ConstraintViolation exceptions with their committed prefixes. MCT, MET and MST each raise on 26 pinned graphs. OLB raises on eight, while FastestNode always returns a valid result. In the pinned tests the unchecked scans can select a forbidden node and raise during insertion. Such a failure may agree with the model while violating the independent feasibility property. Prefix inputs are excluded from the dispatcher replay because this model starts empty. Their Python outcomes remain in the results. These source models use handwritten projections and normalized primitives. Translating full classes automatically remains open. The controller accepts validated grids and the Lean CLI is a test interface for that schema.

## Reproduce

Use the [project setup](../README.md), then run the following commands from the project root. The normal environment supplies the toolchain and HEFT dependencies. The second environment needs only the dependencies listed here.

```sh
lake build PyLean.Whole PyLean.DagPolicy PyLean.DagWitness
python -m pythonlean.dags --check
python -m unittest discover -s tests -p test_dags.py -v

python3.13 -m venv .deps/dag-env
.deps/dag-env/bin/pip install networkx==3.6.1 numpy==2.4.1 pydantic==2.12.5 pysmt==0.9.6 z3-solver==4.15.4.0 psutil==7.2.2 scipy==1.17.0
git init -q .deps/dag-saga
git -C .deps/dag-saga fetch --depth=1 https://github.com/ANRGUSC/saga.git e48e9aef4064147afcd5777f4fd99821eca8a434
git -C .deps/dag-saga checkout -q --detach FETCH_HEAD
.deps/dag-env/bin/python -m pythonlean.dags_suite --saga .deps/dag-saga --check
.deps/dag-env/bin/python -m pythonlean.dags_nested --saga .deps/dag-saga --check
```

The first driver sets Python's hash seed to zero on both child processes. The second re-executes itself with that seed. Use `--stage python` or `--stage policies` on the second driver to isolate individual measurements. Each driver records results in `results/dags/`. The `--check` option compares all stable results and selected replay traces against [the archived data](../artifacts/dags/). The first witness for each scheduler, input group and failure signature is executed a second time. Negative controls check missing and duplicate tasks, overlap, release, duration, eligibility, precedence, and preservation of previous bookings.

## Full HEFT results

| Per revision | [Original](../artifacts/dags/base.json) | [PR 75](../artifacts/dags/pr75.json) |
|---|---:|---:|
| Complete graph calls | 1,094 | 1,094 |
| Rank orders matching independent recurrence | 1,094 | 1,094 |
| Whole executions agreeing with Lean | 1,094 | 1,094 |
| Feasible graphs fully scheduled | 157 / 938 | 938 / 938 |
| Calls that abort with a nonempty prefix | 468 | 156 |
| Successful insertions ahead of an existing task | 1 | 2 |
| Total placements including prefixes | 1,842 | 3,887 |

The 156 infeasible cases forbid placement of the sink. Original SAGA reports a specific forbidden processor even in that case. The reference rule detects an empty candidate set before a processor query and reports no offending processor. Consequently agreement of the *entire* reference observation on the original is 157/1,094. The patch agrees in all 1,094 cases. Local HEFT optimality does not imply globally minimal makespan.


### A globally better schedule

A separate post-hoc four-task example tests the stronger claim of minimum makespan. The source forks to tasks 1 and 2, which join at task 3. Costs are (2, 2, 10, 2), processor speeds are (1, 2), all assignments are allowed and remote transfer takes three ticks. The rank order is 0, 2, 1, 3.

| Task | HEFT processor and interval | Alternative processor and interval |
|---|---|---|
| 0 | fast [0, 1) | fast [0, 1) |
| 2 | fast [1, 6) | fast [1, 6) |
| 1 | slow [4, 6) | fast [6, 7) |
| 3 | fast [9, 10) | fast [7, 8) |

HEFT finishes task 1 a tick earlier by moving it to the slow processor. The transfer back delays the join to tick nine. The alternative finishes **two ticks earlier**. The [closed Lean witness](../PyLean/DagWitness.lean) establishes the patch's complete greedy execution, both modeled makespans of ten, and a safe, covering alternative of length eight. This refutes global optimality without requiring a lower bound. A separate Python enumeration gives eight as the optimum. [Original trace](../artifacts/dags/base-diamond.json) · [PR 75 trace](../artifacts/dags/pr75-diamond.json)

## Returned schedules and counterexamples

| Property probe | Valid schedules / calls | Other observations |
|---|---:|---|
| Fresh, unrestricted | 598 / 624 | 26 solver conversion exceptions |
| Release at tick two | 520 / 624 | 78 early starts and 26 solver conversion exceptions |
| Sink restricted to processor 0 | 126 / 624 | 446 placement exceptions, 26 forbidden assignments and 26 solver conversion exceptions |
| Existing source booking | 442 / 624 | 26 missing-task outcomes, 26 changed prefixes, 26 timeouts and 104 exceptions |

See [all 24 scheduler rows](../artifacts/dags/suite.json) and [replayed counterexamples](../artifacts/dags/witnesses.json). The primary matrix has 2,496 calls. HEFT and FastestNode meet all four predicates throughout this matrix. BruteForce returns globally optimal schedules on 26/26 unconstrained cases. These small instances favor concentrating tasks on the faster processor. The number of other heuristics tying the optimum here offers limited information about larger graphs.

The two-task chain already distinguishes several behaviors.

* PEFT constructs a new schedule, so the result can place the sink on the forbidden processor or move an already placed source. Verify propagation of constraints and existing bookings before claiming extension correctness.
* FCP's initial queue admits only unscheduled tasks of indegree zero. When the only source is already scheduled, the dispatcher waits on an empty queue. All 26 resume probes hit the time budget. The timeout and source inspection alone cannot prove a Lean liveness theorem.
* Standard SAGA networks add infinite-speed local links. SMT passes their speeds to a rational constructor, which raises OverflowError before solving. SMT explicitly ignores release and partial-schedule arguments. Its results on those profiles describe the test interface only.

A separate [SMT positive control](../artifacts/dags/smt.json) sets *all* links, including both self links, to unit speed. This changes the problem by making even local communication take three ticks. The validator and exhaustive enumerator both account for the change. Z3-backed SMT meets the configured 0.001 makespan tolerance and all validity conditions in 26/26 controls. These outcomes are separate from the original failures. Several optimal assignments can have the same makespan. CI checks both archived and fresh solver results for all constraints and the objective bound, allowing different optimal choices.

### Per-scheduler results

Each input profile contains 26 calls. Counts in the first four columns require a valid complete schedule for that profile. The optimum column requires a valid plain schedule attaining the enumerated optimum. Seconds sum only the 104 Python scheduler calls per row, including timeouts.

| Scheduler | Plain | Release | Pinned | Resume | Plain optimum | Seconds |
|---|---:|---:|---:|---:|---:|---:|
| BIL | 26 | 26 | 24 | 0 | 2 | 0.115 |
| BruteForce | 26 | 26 | 0 | 26 | 26 | 0.649 |
| Cpop | 26 | 26 | 0 | 26 | 26 | 0.132 |
| DPS | 26 | 0 | 0 | 26 | 26 | 0.046 |
| Duplex | 26 | 26 | 0 | 26 | 26 | 0.040 |
| ETF | 26 | 26 | 0 | 26 | 26 | 0.026 |
| FCP | 26 | 26 | 0 | 0 | 26 | 26.118 |
| FLB | 26 | 26 | 26 | 0 | 0 | 0.046 |
| FastestNode | 26 | 26 | 26 | 26 | 26 | 0.021 |
| GDL | 26 | 26 | 6 | 26 | 0 | 0.098 |
| Hbmct | 26 | 0 | 0 | 0 | 26 | 0.049 |
| Heft | 26 | 26 | 26 | 26 | 26 | 0.027 |
| Hybrid | 26 | 26 | 0 | 26 | 26 | 0.128 |
| MCT | 26 | 26 | 0 | 26 | 26 | 0.022 |
| MET | 26 | 26 | 0 | 26 | 26 | 0.019 |
| MST | 26 | 26 | 0 | 26 | 26 | 0.020 |
| MaxMin | 26 | 26 | 0 | 26 | 26 | 0.027 |
| MinMin | 26 | 26 | 0 | 26 | 26 | 0.039 |
| Msbc | 26 | 0 | 0 | 0 | 26 | 0.067 |
| OLB | 26 | 26 | 18 | 26 | 0 | 0.021 |
| PEFT | 26 | 26 | 0 | 0 | 26 | 0.043 |
| SMT | 0 | 0 | 0 | 0 | 0 | 0.059 |
| Sufferage | 26 | 26 | 0 | 26 | 26 | 0.031 |
| WBA | 26 | 26 | 0 | 26 | 26 | 0.026 |

## Nested classes and stochastic scheduling

The [source inventory](../artifacts/dags/nested.json) scans all Python files under `src/saga/schedulers` and records module-level classes with a base name ending in `Scheduler`. The [nested driver](../pythonlean/dags_nested.py) checks that the 24 exported classes plus its 15 additional classes cover the 39 names exactly. This measures **class-level exercise at one configuration**, with no guarantee of branch, policy-combination, or proof coverage. These are development tests.

Ten more classes accept the deterministic interface above. They returned 682 valid schedules across 1,040 calls. Each profile again has 26 cases. The Parametric configurations use upward ranking and earliest-finish insertion, with depth one or the default two-task sufferage window where applicable. Inspirit uses threshold and ready increment one. Its offline component is HEFT. [Replayed nested examples](../artifacts/dags/nested-witnesses.json) include a failure on an ordinary, unrestricted DAG. With edges 0→1→2→3 and 0→3, the depth-one subgraph from task 0 includes 3 while omitting 2. Trying to place 3 raises ValueError because its parent 2 has no booking.

| Scheduler | Plain | Release | Pinned | Resume | Plain optimum | Seconds |
|---|---:|---:|---:|---:|---:|---:|
| FIFO | 26 | 0 | 26 | 26 | 0 | 0.191 |
| FrontierHeft | 26 | 0 | 0 | 0 | 26 | 0.434 |
| InspiritFIFO | 26 | 0 | 26 | 26 | 0 | 0.379 |
| Inspirit | 26 | 0 | 0 | 0 | 26 | 0.222 |
| MT | 26 | 26 | 0 | 0 | 26 | 0.129 |
| MaxTP | 26 | 26 | 26 | 26 | 8 | 0.141 |
| MultiObj | 26 | 26 | 22 | 26 | 0 | 0.156 |
| ParametricKDepth | 18 | 18 | 0 | 0 | 18 | 1.675 |
| Parametric | 26 | 26 | 26 | 26 | 26 | 0.063 |
| ParametricSufferage | 26 | 26 | 0 | 26 | 26 | 0.133 |

A second, separately constructed [depth-one trace](../artifacts/dags/lookahead.json) uses a two-task chain and reverses the processors' speeds. CPython profiling records the actual schedules returned by each inner call. For the source, the first processor forecasts a makespan of four and the second forecasts two. The parent scheduler selects the first. [Its candidate comparison](https://github.com/ANRGUSC/saga/blob/e48e9aef4064147afcd5777f4fd99821eca8a434/src/saga/schedulers/parametric/components.py#L246-L254) reads the unchanged outer schedule's makespan on each iteration. Removing the profiler reproduces the same valid schedule of length four. This refutes the conjecture that this implementation picks a processor with minimum predicted makespan. The trace is outside the matrix and resource measurements.

Five other classes take stochastic networks and workloads. We use the 26 plain instances, independent two-point work distributions {c, c+2} for each task, NumPy seeds zero and one, and both local communication laws. A point network distribution keeps speeds and edge sizes fixed. Each class returned 52/52 valid default-link outcomes and 52/52 valid finite-link outcomes. The three estimate schedulers return ranked plans, which the experiment samples once per trial. OnlineHEFT and OnlineParametricScheduler return actual schedules. The validator checks realized work against each task's support and checks feasibility for that realization. EstimateStochasticScheduler wraps HEFT with the mean, the same configuration as MeanHeftScheduler. SheftScheduler adds a standard deviation. OnlineParametricScheduler uses the same upward-rank placement with mean estimates. Each schedule and its sample have a shared two-second wall budget. These 520 bounded observations say nothing about expected makespan, tail risk or all possible draws.

## Resources and interpretation

Runs use CPython 3.13.18, Linux x86-64 and Lean 4.36.0. Times include Lean process startup and replay, and exclude dependency installation and proof-library builds. Peak memory sums resident memory of the process tree sampled roughly every 10 ms. Shared pages can be counted repeatedly and brief peaks can be missed. Each row describes one run. HEFT timings precede the separate post-hoc diamond replay. No inference calls or manual per-case changes occur during replay. Development effort and tokens were unmetered.

| Run | Seconds | Peak MiB |
|---|---:|---:|
| [Original HEFT](../artifacts/dags/base-resources.json) | 4.287 | 792.55 |
| [PR 75 HEFT](../artifacts/dags/pr75-resources.json) | 3.100 | 768.95 |
| [24 schedulers and SMT control](../artifacts/dags/suite-resources.json) | 61.804 | 87.97 |
| [Five-policy replay](../artifacts/dags/policies-resources.json) | 10.269 | 786.12 |
| [15 nested classes](../artifacts/dags/nested-resources.json) | 9.893 | 91.75 |

### Native solver isolation

A subsequent [CI execution](https://github.com/ANRGUSC/python-lean/actions/runs/50034912609) terminated with a native fault after the main scheduler matrix. The finite-link control now uses a separate Python interpreter with fault diagnostics, isolated solver state and a parent process for RSS sampling. A nonzero child exit aborts the run. The original measured timings above precede isolation. All 26 controls must pass independent schedule and objective validation, including any alternate optimal assignments selected by the solver.
