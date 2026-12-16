# Verify another Python routine

A new routine needs a description of its Python behavior, a translation, a certificate relating the two and an independently stated property. The trusted part is smallest when both sides can be generated from audited, separately inspectable representations.

## General command compiler

After setup, run the following on a function that mutates a dictionary through an alias.

```sh
python -m pythonlean.compiler examples/effects.py post > /tmp/Post.lean
echo '#eval IO.println (display (target extracted 8 [.fields false [("sbalance",5)], .i (-3)]))' >> /tmp/Post.lean
lake env lean /tmp/Post.lean
```

The result includes `error ValueError` and a balance of 2. The function writes before raising. String keys carry an `s` prefix and integer keys carry an `i` prefix. The generated `extracted_preserves` theorem is quantified over every recursion depth. Choose a sufficient depth for your application theorem, or prove a result for every bound as in [negative power](../PyLean/Applications.lean). Check [the domain](framework.md) before interpreting any theorem as a statement about Python.

## A scalar example

After [setup](../README.md#reproduce), save this function in `energy.py`.

```python
def energy(x: int, y: int) -> int:
    return x * x + y * 2
```

```sh
python -m pythonlean.generate --pure energy.py > Energy.lean
lake env lean Energy.lean
```

The [integer adapter](../pythonlean/pure.py) emits a Leanfran definition, a reflected expression such as `energySource` and a proof `energy_preserves` for all integer arguments. Append the following to the generated file and rerun Lean.

```lean
open PyLean.Pure

theorem energy_lower (x y : Int) :
    2 * y ≤ energySource.eval [x, y] := by
  rw [energy_preserves]
  change 2 * y ≤ x * x + y * 2
  have h : 0 ≤ x * x := by simpa [Int.pow_succ] using Int.sq_nonneg x
  omega
```

Keep application theorems in a separate importing module for continued development. [Three checked examples](../PyLean/Pure.lean) have [separate application proofs](../PyLean/Correctness.lean). A [negative test](../tests/test_validation.py) turns an addition into a subtraction and requires Lean to reject the forged equivalence.

**Supported syntax.** Top-level, undecorated functions with one or more positional integer parameters, an integer result and one return expression. Use plain identifiers starting with a lowercase letter, bound variables, nonnegative integer literals, addition, subtraction and multiplication. Inputs are exact built-in integers, excluding Boolean values and overloaded operators. Negative inputs and results are valid. There are no mutations, exceptions or divergence in this fragment. Resource failures are excluded. Parameter lookup uses generated positions in the full argument list. The total evaluator's default for out-of-range positions is unreachable for a validated binding.

The frontend rejects other constructs including calls, defaults, imports, decorators, loops, indexing, division, floats and dynamic dispatch. Lean name conflicts and unsupported translation forms may also prevent compilation. Always run Lean on generated output. The input is a trusted local source file. Validation precedes loading function definitions for Leanfran inspection.

## Specialized adapters for stateful routines

1. Pin files and review the exact slice. Declare an input snapshot, observable return, exceptions, post-state and assumptions about external operations. For HEFT see [Types](../PyLean/Types.lean) and [Schedule](../PyLean/Schedule.lean).
2. Decode only supported constructs. Generate the source semantics and module-specific proof obligations. Reject unreviewed syntax. The [SAGA adapter](../pythonlean/generate.py) specializes a fixed control-flow pattern. Updating a digest alone does not validate a new revision.
3. Define a target independent of the source evaluator. For strict minimum loops, instantiate `Scan.compile` with a proof of equivalence for each iteration. It handles short-circuit errors and ties. Use `Scan.minimum` under its successful-query hypothesis.
4. Construct a `Certificate Input Observation`. Prove the target property against an independent predicate, then use `Certificate.transfer` with that predicate. Add the new theorem to [Audit.lean](../Audit.lean). Include counterexamples to unjustified hypotheses.
5. Compare against the actual Python implementation. Use the same observation type in a Stateright model, save violations, test broken targets and measure coverage. Pin the runtime environment and document the remaining trusted components.

## Translation and semantics study

| Component | Evidence from this project | Decision |
| --- | --- | --- |
| [PastaLean](https://github.com/siddhartha-gadgil/PastaLean/tree/cb7bae468344cf75178723e8fdf02c96ab4e3218) | Its strict Python frontend produced JSON for the original scheduler, the two schedule helpers and scalar examples. It normalizes `next(iter(...))` to `__pl_first`. The [driver](https://github.com/siddhartha-gadgil/PastaLean/blob/cb7bae468344cf75178723e8fdf02c96ab4e3218/src/transpile/driver.py) distinguishes exact and approximate arithmetic modes. | Reuse `translate_to_json` with best-effort lowering disabled. We did not build the whole Mathlib backend or treat either numerical mode as a proof of CPython behavior. |
| [Leanfran](https://github.com/conao3/lean-leanfran/tree/6a3027e41fe2cdf86f70692b8a36e4648aff955a/langs/Python) | `Fn` on the unmodified scheduler rejects the unannotated `self`. This first diagnostic is a regression test. Its Python `Translator.definition` emitted the typed integer functions that Lean checked against the independently reflected expressions. | Reuse the Python translator for the pure fragment. The specialized HEFT projection handles the stateful path. The full Leanfran CLI is unnecessary here. |
| [PySem, Brunswic et al.](https://arxiv.org/pdf/2612.07467) | Sections 2–3 and Appendix A describe executable Python 3.13 semantics, result/state relations, exception preservation and equivalence of successive interpreters. The paper separates parser, CPython agreement and compiled floating-point assumptions. | Adopt the explicit observation and preservation pattern. This was a paper-level investigation. No PySem interpreter was linked or theorem imported. A future integration would need a pinned implementation, an encoding of the schedule heap, and specifications for imported Python packages. |
| [Stateright Frontends](https://github.com/ANRGUSC/stateright-frontends/tree/94417d7d7a6c2ba6d3488f12ac5584562983e4d9) | The Python Model API, TL engine and replay protocol ran against real Python and the native Lean executable. | Keep bounded checks independent of the proof kernel. [Results and Nagini](experiment.md). |

The Python frontends are pinned by revision in [sources.json](../sources.json). Their own Lean toolchains differ. The polynomial path uses their Python components. The benchmark also elaborates Leanfran definitions with the pinned Py.lean runtime under this repository’s Lean toolchain.
