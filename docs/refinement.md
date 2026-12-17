# Repairing counterexamples after the freeze

This is an engineering regression study. The [frozen experiment](transfer.md) remains the only estimate on the file-disjoint evaluation set. We read its failed examples to drive the changes described here, including the public benchmark cases. We made no additional claims about unseen programs.

The starting point was 36 unsuccessful calls on 13 functions across development, evaluation and HumanEval. Some returned an internal limit or a value the original observer could not represent. The [driver](../pythonlean/refine.py) reopens the original source by hash, asks the new compiler for a term, checks an equality in Lean and executes CPython and the executable Lean target. The observer retains the previous typed encodings and adds mixed lists, tagging every element and preserving floating-point bits. Element types matter even if Python would consider two values numerically equal.

## What the failures taught us

| Cumulative changes | Previously failing calls now matching | Still open at that stage |
|---|---:|---:|
| [Finite signed divmod, nonescaping character views, recursive effects and fuel](../artifacts/first-refinement.json) | 16 | 20 |
| [Compensated summation](../artifacts/compensated.json) | 18 | 18 |
| [Mixed lists and indexed row mutation](../artifacts/cells.json) | 35 | 1 |
| [Stream filtered reductions](../artifacts/refinement.json) | 36 | 0 |

* **Numeric operations.** The [residual model](../PyLean/Residual.lean) lifts two finite floats to a common dyadic denominator. It computes the truncating remainder as an integer, then corrects its sign and the binary64 quotient. Lean checks the integer decomposition and the zero-divisor exception. This leaves native float addition, division, bit conversion, rounding and nonfinite divmod outside the result. A directed grid covers 176 float operations with signed zeros, very large values and subnormals. Two trigonometric series still differed in their final bits. We implemented Neumaier accumulation for generator sums following the [CPython 3.13.18 fast path](https://github.com/python/cpython/blob/v3.13.18/Python/bltinmodule.c#L2676-L2728). Arbitrary mixed wide integers remain unsupported.
* **Control flow.** Repeated index-only access to a fresh character list can use the original string. The compiler inspects all uses, and rejects the optimization on escape, slicing or possible mutation. Length and optional index lemmas justify that view. We allowed an integer-literal increment to a local on a read-only recursive path. Two model iteration exhaustions received a budget of 16,384 instead of 1,024. This is an explicit diagnostic retry. Neither the reference input nor any expected value changed.
* **Heap.** A [cell](../PyLean/Collections.lean) contains a tagged scalar or a heap address. An outer comprehension producing fresh integer vectors allocates separate row addresses. Reusing an existing variable twice stores the same address twice. Directed cases and kernel witnesses distinguish these behaviors. The tag round-trip theorem covers every cell. Promotion of an integer vector to a mixed list preserves the address. These changes handle the dynamic programming table in longest common substring and mixed integer/float recurrence outputs. They do not establish general object-graph correctness. Cycles, unrestricted nested construction, arbitrary methods, fully general list operations and escape analysis across calls are still missing.
* **Memory.** One perfect-number predicate traverses 16,775,168 candidate indices. A materialized list exceeded the 100,000-element model cap. The new [streaming semantics](../PyLean/Streaming.lean) handles a class of filtered integer sums over ranges with either stride direction. The generic theorem equates tail recursion with a materialized list fold for any accumulator type and step that can fail. A separate rule characterizes the remainder test on nonzero integers. The frontend's recognition of the loop and its pure bindings is still trusted. Other uses of range retain the cap.

## Reproduce

After bootstrap and `lake build PyLean`, run `python -m pythonlean.refine --check` for all executable calls on the originally affected routines, then `python -m pythonlean.refine --sweep --check` for the broader replay. Each command saves the newly generated source, axiom reports and observations under results/transfer. The regression test checks that each archived stage retains every original discrepancy in its numerator or remaining failures. A successful individual execution is bounded evidence only.


The [full sweep](../artifacts/sweep.json) regenerates all 194 previously certified declarations, including declarations without probes. All 860 originally executed observations now match, including all 36 formerly unsuccessful ones. There are 185 further directed matches and no recorded regressions. This is 860 of 2,585 available calls across the three populations. The other 1,725 remain unevaluated. No additional routine is credited to the frozen evaluation. The [full rerun](../artifacts/sweep-time.json) took 121.963 seconds with a sampled peak of 883.6 MiB on a contended host, excluding dependency and common library builds. The control runs use no inference calls or manual per-case edits. The development effort to design new rules is unmetered.

## Apply the revised compiler

For an isolated top-level function, emit a Lean module and ask Lean to check it.

```sh
lake build PyLean.Streaming
python -m pythonlean.refine --emit examples/arithmetic.py square_distance >/tmp/Distance.lean
lake env lean /tmp/Distance.lean
```

The module defines `extracted` and a proof `extracted_preserves` quantified over call depth. The default iteration limit is 1,024. Set `--limit N` to choose a different positive limit. Equal internal cutoffs on both sides still satisfy the theorem. The elaborator, binding decisions and modeled primitives remain external to this compiler theorem. To start with a literal Python string and a separate interpreter, see the [exact integer fragment](text.md).


## Closing the replay gaps on the evaluation certificates

Three of the 25 evaluation certificates had no literal, full-arity calls. Examples used local variables, assertions or arithmetic inside the arguments. After evaluation we supplied twelve inputs for totient, eight for Karatsuba and six for the harmonic progression, including a zero starting value and a zero denominator. These directed inputs are additional to the frozen 2,585 probes.

The first repair pass matched 22 of those 26. Four successful float sums in the harmonic series returned an internal unsupported-operation marker in Lean. The [current compiler](../pythonlean/refine.py) handles numeric lists with the same compensated step as generator sums. The [integer preservation lemma](../PyLean/Collections.lean) proves this dispatch leaves the previous sum unchanged when the argument evaluates to an integer vector. Imported floating-point semantics remain external.

The [supplement](../artifacts/supplement.json) preserves the old and new outcomes. The [driver](../pythonlean/supplement.py) compares code generation for all 194 prior certificates and rechecks the nine changed programs as well as the three formerly unprobed programs, allowing for overlap. All 26 additional calls and all 44 affected original calls matched after the change. Run `python -m pythonlean.supplement --check` to reproduce the comparisons. The standalone `--emit` command uses this latest implementation. The original follow-up commands retain the first repair pass so their archived digests remain reproducible.
