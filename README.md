# Python–Lean

[![Verification](https://github.com/ANRGUSC/python-lean/actions/workflows/verify.yml/badge.svg)](https://github.com/ANRGUSC/python-lean/actions/workflows/verify.yml)

[**Explore the dashboard**](https://anrgusc.github.io/python-lean/) · [Proof boundary](docs/framework.md) · [Reproduction and results](docs/benchmark.md) · [SAGA traces](artifacts/traces/) · [Add a routine](docs/extend.md)

Python–Lean takes an existing Python function, expresses its behavior as a state transformation and generates a Lean 4 theorem that compilation preserves the modeled observation. A separate proof establishes a mathematical property. To transfer that property back, use the generated equality or a [certificate](PyLean/Core.lean).

**What is trusted?** Lean checks the translation from the elaborated command language to executable functions. The Python parser, elaborator and primitive contracts must still be reviewed. A successful certificate alone says nothing about whether the original algorithm solves the right problem.

## Four new repositories and all 39 SAGA scheduler classes

* [Frozen transfer study](docs/blind.md) · 816 declarations. The new compiler increased gated command certificates from 41 to 57. [Scan a package](docs/production.md) with `python -m pythonlean.verify /path/to/package --out results/new-scan`. Two later exact-source proofs cover escaping and the subfactorial recurrence.
* [SAGA audit](docs/ledger.md) · 4,056 calls. Lean checked all 3,304 returned schedules. Of 2,888 valid schedules, 2,174 attain the minimum possible makespan on their inputs and 714 have verified faster alternatives. The proofs concern concrete schedules under integer timing. General correctness of all 39 Python classes remains open.
* [Matched correctness experiment](docs/production.md#matched-finite-verification) · Python–Lean, Nagini and ESBMC on the same nine values and a false control.

## Earlier results on new programs

[Research paper](paper/Python-Lean-Transfer.pdf) · [LaTeX source](paper/Python-Lean-Transfer.tex) · [Program explorer](https://anrgusc.github.io/python-lean/) · [Reproducibility guide](docs/transfer.md) · [Comparison protocols](docs/competitors.md)

We froze 1,000 public functions from four projects before optimization. The wider compiler checked **25 of 200** held-out command translations. **18 of 200** matched every available probe. None of the 76 held-out production library routines received a certificate or contributed a literal call. The principal barriers are Python binding, dynamic containers, decorators and missing library semantics. We have no evidence for a 95% coverage claim or an overall lead over the alternatives.

| Population | Earlier certificates | Extended certificates | Extended routines matching all probes | Matched / executed / available calls |
|---|---:|---:|---:|---:|
| Development, 800 | 64 | 100 | 68 | 330 / 340 / 1,262 |
| Held out, 200 | 17 | 25 | 18 | 103 / 113 / 316 |
| HumanEval canonical solutions, 164 | 49 | 69 | 59 | 391 / 407 / 1,007 |

* [Source strings](docs/text.md) now enter a restricted Lean parser, an independently defined integer interpreter and the command compiler. Eleven exact definitions include a [factorial loop without fuel](PyLean/FoldExamples.lean), a [grid key and a heap index family](PyLean/IndexContracts.lean). The new [polynomial generator](pythonlean/laws.py) infers and proves finite differences on source strings. The general compiler still trusts its frontend.
* [Synthesis](docs/synth.md) uses Property Scout, Stateright and Z3. Lean checked all eight learned contracts in two selected families. A wrong XOR coefficient failed. A separate [halving proof](PyLean/SynthPower.lean) derives an explicit recursion budget.
* [Pydantic](PyLean/NameContracts.lean) supplies two real name predicates. The Lean model proves disjointness on arbitrary strings. A separate replay covers 682 calls. [Rounding](PyLean/Rounding.lean) proves a half-unit error bound and even ties against a decoded binary rational.
* [Baselines](docs/competitors.md) include Leanfran, PastaLean, Nagini, ESBMC and a [separate agent](docs/independent.md). On [four matched integer specifications](docs/competitors.md#matched-integer-specifications), Nagini and Python–Lean both proved all four and accepted no false mutants. [Raw evidence](artifacts/transfer/) includes every rejection and disagreement.

**Comparable translation endpoint.** On the same 200 functions, [PastaLean elaborated 52 definitions, Python–Lean 37 and Leanfran one](docs/competitors.md#common-elaboration-endpoint). Of the first two systems, 29 definitions overlap. Elaboration alone establishes neither Python agreement nor the intended application property. The 25 Python–Lean certificates above also passed a domain gate.

**After evaluation** we used the 36 recorded differences to improve float operations, recursion, aliasing, mixed lists, matrix writes and streaming reduction. [All 860 formerly executed calls now match](docs/refinement.md), including prior failures. The other 1,725 available calls were outside this replay. A [supplement](artifacts/supplement.json) adds 26 directed calls on the three evaluation certificates without probes and records four further differences, all fixed. This is regression evidence on known inputs. The frozen coverage and fidelity estimates above remain unchanged.

## HEFT on whole graphs

For a well-formed finite graph, positive durations and rank weights, exact time and a safe initial ledger, Lean proves the [original scheduler model](docs/whole.md) succeeds exactly when **every unplaced task may use every processor**. The [PR #75](https://github.com/ANRGUSC/saga/pull/75) model requires at least one eligible processor per task. It preserves earlier assignments, respects transfer delays and nonoverlap, and chooses a minimum feasible finish time at each new placement. The graph adapter and normalization to integer costs remain trusted.

In [1,094 paired graph executions per revision](docs/dags.md), Python and Lean agreed on final schedules or failure prefixes. The original finished 157 of 938 feasible graphs and the patch finished all 938. A [closed Lean witness](PyLean/DagWitness.lean) gives both revisions a makespan of 10 despite a feasible plan of 8. Across 39 scheduler classes there are 4,056 additional bounded Python calls. Five other policy models agreed with Python on 390 executions. A [compositional theorem](PyLean/DispatchWhole.lean) now proves complete placement, safety and optimal append decisions for MCT, MST, MET, OLB and FastestNode under policy-specific eligibility conditions. [A two-task trace](artifacts/dags/lookahead.json) records a depth-one scheduler choosing the candidate with forecast 4 when 2 was available.

## The first bug and the fix

One job can run on CPU 0 and would finish at time 1. CPU 1 is forbidden. [Original HEFT](https://github.com/ANRGUSC/saga/tree/5b20e8d31aec029b0a4d785b8d55d49d9444ea13) queries both, raises and leaves the job unassigned. [SAGA PR #75](https://github.com/ANRGUSC/saga/pull/75) filters first and preserves the chosen start.

| Evidence | Original | PR #75, pinned head |
| --- | --- | --- |
| Closed in the formal model | [Observation equality](PyLean/Generated.lean) and [refutation by witness](PyLean/Correctness.lean) | [Observation equality, corrected witness and empty candidate behavior](PyLean/Patched.lean) |
| Conditional application theorem | An optimal assignment on a valid snapshot exists as the outcome exactly when every processor is eligible | Whenever a feasible processor exists the outcome is an eligible minimum on valid snapshots |
| Bounded CPython vs Lean | 6,736 cases, no discrepancies on exact ticks | 6,736 cases, no discrepancies on exact ticks |
| Feasible but failed | 4,634 of 5,684 | 0 of 5,684 |

This one-step result covers one fresh task, distinct processors, well-formed bookings, positive durations, stable inputs and exact natural-number time. The [arithmetic counterexample](artifacts/pr75/rounding.json) at 2⁵³ survives as a model boundary. This work makes no claim of global makespan optimality. [Property discovery](pythonlean/discover.py) also tests weaker guards. [ETF and PEFT](PyLean/Selectors.lean) reuse the selection theorem on their own scores.

## Earlier benchmark of 120 routines

| Split | Lean certificates | All attempted calls agreed per routine | Calls agreeing | Rejected routines |
| --- | ---: | ---: | ---: | ---: |
| Development | 66 / 96 | 65 | 312 / 313 | 30 |
| Held out, first evaluation | 11 / 24 | 9 | 61 / 64 | 13 |
| Total, first evaluation | **77 / 120** | **74** | **373 / 377** | **43** |
| Regression after fixes, same corpus | 77 / 120 | 76 | 376 / 377 | 43 |

The original denominator is 572 example calls. Translation rejected routines covering 195 of them. Three discrepancies led to changes in binary64 division and tuple iteration. The remaining [negative exponent](PyLean/Applications.lean) exhausts any modeled fuel, while CPython raises `RecursionError`. The [frozen reports](artifacts/frozen/) and [later replays](artifacts/regression/) are separate. No claim of mathematical correctness is made for all 77 routines.

## Reproduce

The proof library uses Lean 4.36.0 and Lake with no Mathlib dependency. The following checks the committed modules and the standard-axiom audit.

```sh
lake build
lake env lean Audit.lean
make kernel
```

For all experiments use Linux x86-64, CPython 3.13, Make, Git, Rust 1.90, JDK 21 and the pinned Lean toolchain. Bootstrap downloads the [locked dependencies](sources.json) and builds Stateright-TL.

```sh
python3.13 -m venv .venv
. .venv/bin/activate
make bootstrap
make full
```

To translate a new function after setup and build, run

```sh
python -m pythonlean.refine --emit examples/effects.py post > /tmp/Post.lean
lake env lean /tmp/Post.lean
```

For a smaller independent translation check, run `python -m pythonlean.generate --pure examples/arithmetic.py`. This route checks Leanfran output against reflected PastaLean syntax. See the [supported fragment and trust assumptions](docs/framework.md), [baseline comparisons](docs/benchmark.md), [original HEFT experiment](docs/experiment.md) and [original design brief](docs/brief.md).

## Contributing

We welcome contributions, including AI-assisted work. See [CONTRIBUTING.md](CONTRIBUTING.md) for project-specific starting points and review guidelines.
