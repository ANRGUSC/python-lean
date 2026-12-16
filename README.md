# Python-Lean

[![Verification](https://github.com/ANRGUSC/python-lean/actions/workflows/verify.yml/badge.svg)](https://github.com/ANRGUSC/python-lean/actions/workflows/verify.yml)

**Can a faithful translation expose a false claim about the original Python?** In SAGA's HEFT scheduler the answer is yes. Give a single task two idle processors and allow it on just one. The eligible processor could finish at time 1. HEFT still raises `ConstraintViolation` and makes no assignment, even when it visits the eligible processor first.

[Read the experiment](docs/experiment.md) · [Inspect the semantics](docs/semantics.md) · [Verify another routine](docs/extend.md) · [Original brief](docs/brief.md)

## What is proved

The case study covers one decision in [SAGA at 5b20e8d](https://github.com/ANRGUSC/saga/blob/5b20e8d31aec029b0a4d785b8d55d49d9444ea13/src/saga/schedulers/heft.py#L61-L90). The source iterates through every processor. A [forbidden-node query](https://github.com/ANRGUSC/saga/blob/5b20e8d31aec029b0a4d785b8d55d49d9444ea13/src/saga/__init__.py#L810-L815) aborts the loop before the final write.

| Evidence | Result | Inspect |
| --- | --- | --- |
| Closed Lean proofs in the formal model | A left-to-right Python scan and a functional Lean reduction have identical observations. A two-processor witness refutes the general claim. | [Preservation](PyLean/Generated.lean) · [Refutation](PyLean/Correctness.lean) |
| Conditional application theorem | For a fresh task on distinct, nonempty processors with ordered, nonoverlapping bookings and positive exact durations, HEFT succeeds optimally **if and only if every processor is eligible**. The first minimum wins. | [Optimality](PyLean/Correctness.lean) · [Ties and post-state](PyLean/Update.lean) |
| Bounded CPython comparison | 6,736 inputs, zero mismatches in choice, exception or schedule. In 4,634 inputs a feasible assignment existed and HEFT raised. All 1,050 unrestricted assignments matched exhaustive start-time search. | [Counts](artifacts/summary.json) · [Replays](artifacts/traces/) |
| Outside the arithmetic contract | At release time 2⁵³ a unit job starts one tick too early on CPython. The exact Lean model disagrees. | [Rounding trace](artifacts/traces/rounding.json) |

The model covers natural-number ticks, predecessor arrivals, insertion into gaps, ties, skipped tasks and the first forbidden processor. The proof quantifies over arbitrary finite lists and all feasible start times. The link from CPython to the model depends on an audited source projection, exact operations and library contracts. [See the full boundary](docs/semantics.md) before applying the result to a workload.

## Reproduce

The checked-in Lean proofs require only Lean 4.36.0 and Lake. There is no Mathlib dependency.

```sh
lake build
lake env lean Audit.lean
make kernel
```

For the complete experiment use Linux x86-64, CPython 3.13, Git, Make, Rust 1.90, JDK 21 and the pinned Lean toolchain. The first step downloads [pinned sources](sources.json), installs Python dependencies and builds Stateright-TL.

```sh
python3.13 -m venv .venv
. .venv/bin/activate
make bootstrap
make bench
make kernel
```

`make bench` cleans the local Lake build, validates regeneration, compiles proofs and the executable, audits axioms, runs the tests, explores both input domains, replays stored records and runs Nagini. It compares the new summary with the checked-in counts. Use `make compare` for a warm run without Nagini or `make replay` for the four saved inputs. Fresh outputs go to `results/`.

## How to reuse it

For a file of typed integer expressions the generator reads PastaLean's JSON syntax and separately invokes Leanfran. It emits both a source expression and a target definition, with a theorem for each function.

```sh
python -m pythonlean.generate --pure examples/arithmetic.py > /tmp/Arithmetic.lean
lake env lean /tmp/Arithmetic.lean
```

For a stateful routine, define the observable state and an adapter for its source constructs. Reuse the [certificate and scan rules](PyLean/Core.lean), prove the application property about the target, then transfer it to the source. The [HEFT adapter](pythonlean/generate.py) is specialized to the locked revision. General Python class translation, a proof of CPython itself and global makespan optimality are outside this release.
