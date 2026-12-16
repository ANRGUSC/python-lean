# Python–Lean

[![Verification](https://github.com/ANRGUSC/python-lean/actions/workflows/verify.yml/badge.svg)](https://github.com/ANRGUSC/python-lean/actions/workflows/verify.yml)

[**Explore the dashboard**](https://anrgusc.github.io/python-lean/) · [Proof boundary](docs/framework.md) · [Reproduction and results](docs/benchmark.md) · [SAGA traces](artifacts/traces/) · [Add a routine](docs/extend.md)

Python–Lean takes an existing Python function, expresses its behavior as a state transformation and generates a Lean 4 theorem that compilation preserves the modeled observation. A separate proof establishes a mathematical property. To transfer that property back, use the generated equality or a [certificate](PyLean/Core.lean).

**What is trusted?** Lean checks the translation from the elaborated command language to executable functions. The Python parser, elaborator and primitive contracts must still be reviewed. A successful certificate alone says nothing about whether the original algorithm solves the right problem.

## The first bug and the fix

One job can run on CPU 0 and would finish at time 1. CPU 1 is forbidden. [Original HEFT](https://github.com/ANRGUSC/saga/tree/5b20e8d31aec029b0a4d785b8d55d49d9444ea13) queries both, raises and leaves the job unassigned. [SAGA PR #75](https://github.com/ANRGUSC/saga/pull/75) filters first and preserves the chosen start.

| Evidence | Original | PR #75, pinned head |
| --- | --- | --- |
| Closed in the formal model | [Observation equality](PyLean/Generated.lean) and [refutation by witness](PyLean/Correctness.lean) | [Observation equality, corrected witness and empty candidate behavior](PyLean/Patched.lean) |
| Conditional application theorem | An optimal assignment on a valid snapshot exists as the outcome exactly when every processor is eligible | Whenever a feasible processor exists the outcome is an eligible minimum on valid snapshots |
| Bounded CPython vs Lean | 6,736 cases, no discrepancies on exact ticks | 6,736 cases, no discrepancies on exact ticks |
| Feasible but failed | 4,634 of 5,684 | 0 of 5,684 |

The result covers one fresh task, distinct processors, well-formed bookings, positive durations, stable inputs and exact natural-number time. The [arithmetic counterexample](artifacts/pr75/rounding.json) at 2⁵³ survives as a model boundary. This work makes no claim of global makespan optimality. [Property discovery](pythonlean/discover.py) also tests weaker guards. [ETF and PEFT](PyLean/Selectors.lean) reuse the selection theorem on their own scores.

## A frozen benchmark of 120 routines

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
python -m pythonlean.compiler examples/effects.py post > /tmp/Post.lean
lake env lean /tmp/Post.lean
```

For a smaller independent translation check, run `python -m pythonlean.generate --pure examples/arithmetic.py`. This route checks Leanfran output against reflected PastaLean syntax. See the [supported fragment and trust assumptions](docs/framework.md), [baseline comparisons](docs/benchmark.md), [original HEFT experiment](docs/experiment.md) and [original design brief](docs/brief.md).
