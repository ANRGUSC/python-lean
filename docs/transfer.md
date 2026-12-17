# Verification across a wider Python sample

[Interactive records](https://anrgusc.github.io/python-lean/) · [protocol](../benchmark/panel/README.md) · [comparisons](competitors.md) · [whole HEFT](whole.md) · [source certificates](text.md) · [synthesis](synth.md)

## Three different claims

* **Closed in the specified semantics.** Every string accepted by [the integer grammar](../PyLean/TextParse.lean) evaluates like its compiled program on every positional integer argument list. Nine exact parse witnesses include six unmodified algorithm definitions. File provenance and agreement of this grammar with Python remain external.
* **Conditional on the model.** The wider compiler starts from a proposed command tree. The proof is universal for the command interpreter and compiler at the same fuel, including internal errors. They share primitives and state operations. A faithful Python AST lowering, adequate input model and sufficient resources are required to transfer results to CPython. The general compiler does not discharge these obligations. Separate examples prove [Pydantic name classification](../PyLean/NameContracts.lean), [rounding](../PyLean/Rounding.lean) and [complete HEFT placement](../PyLean/Whole.lean). These are not 125 application proofs.
* **Bounded.** Concrete Python calls probe the model. Matched execution can miss differences on another input. A caught exception counts only when the final observable result and arguments match. One observed disagreement suffices to reject a claim of unconditional correspondence on that input.

## Frozen protocol and results

[Freeze the sources](https://github.com/ANRGUSC/python-lean/commit/ab393a6f4943d269bf98d0d160117b41894a6426) before optimization. [Freeze both compiler arms and scoring](https://github.com/ANRGUSC/python-lean/commit/f2b841e2582a3dac36c6b7485f1e5282ae38e886) before scoring the evaluation partition. The comparison runners were developed separately. This is a file-disjoint split with duplicate-body checks, without any guarantee against related code, other agents' prior knowledge or pretraining contamination. The panel covers public top-level definitions with positional parameters. It does not measure arbitrary projects or methods. Call extraction uses short literal full-arity examples, including public examples for HumanEval. No hidden HumanEval tests or pass@k claims.

The [measured run](https://github.com/ANRGUSC/python-lean/actions/runs/50033794810) produced the [records](../artifacts/transfer/) and the archive SHA-256 `5089c7c7e4b10d072f3c35a7197d1eb5bfa7ce866f9f47b61c53cca5053cfc5a`. A [second run](https://github.com/ANRGUSC/python-lean/actions/runs/50034476719) compared all six reports byte for byte, including a digest of generated Lean source. Timings are separate, descriptive single runs. Wall time includes compilation of the batch, Python and Lean execution and observation validation, excluding dependency setup and building the common library. Process-tree RSS is sampled every 10 ms. Brief peaks may be missed and shared pages counted more than once.

| Split | Arm | Emitted | Certified | Replayed | All probes matched | Calls matched / run / available | s | MiB |
|---|---|---:|---:|---:|---:|---:|---:|---:|
| Dev 800 | Earlier | 88 | 64 | 48 | 39 | 184 / 201 / 1,262 | 3.945 | 855.1 |
| Dev 800 | Extended | 133 | 100 | 78 | 68 | 330 / 340 / 1,262 | 5.933 | 918.9 |
| Eval 200 | Earlier | 25 | 17 | 15 | 14 | 70 / 71 / 316 | 1.445 | 796.6 |
| Eval 200 | Extended | 37 | 25 | 22 | 18 | 103 / 113 / 316 | 18.396 | 811.8 |
| HumanEval 164 | Earlier | 53 | 49 | 47 | 31 | 212 / 297 / 1,007 | 2.971 | 844.7 |
| HumanEval 164 | Extended | 76 | 69 | 66 | 59 | 391 / 407 / 1,007 | 4.173 | 886.3 |

Emitted counts include outputs subsequently excluded by the common domain gate. Certified counts require the gate, an executable Lean definition and a checked command compiler theorem with audited dependencies. Some definitions return explicit unsupported statuses at runtime. Replayed requires at least one encodable probe. The strict last routine count requires a nonempty suite, no skipped input and agreement on every original probe. The extended compiler gained nine evaluation certificates and lost one. Only 18/200 routines and 103/316 available input observations met the stricter criteria. The ten execution discrepancies were five unsupported list element types, three unsupported list calls, one missing float operator and one size limit. All are failures.

Of 620 TheAlgorithms routines, 123 received certificates. Of 380 production functions, two Pydantic development functions did. No selected NetworkX or NumPy function passed. Neither Pydantic predicate had a benchmark probe. [A separate experiment](../pythonlean/names.py) runs both actual imported functions on all strings of length 0–4 over four characters, including a non-ASCII letter. The 682 checks and [joint exclusion theorem](../PyLean/NameContracts.lean) do not change the frozen scores. Even a perfect educational score would be insufficient for the production goal.

## Reproduction and extension

Use Linux, CPython 3.13, the exact wheels in requirements.txt and the toolchain in lean-toolchain. After `make bootstrap` and `lake build PyLean`, run `make transfer`, `make evidence`, `make graphs` and `make kernel`. The [baseline instructions](competitors.md) cover independent tools and separate environments. Raw generated batches and all diagnostics go to results/transfer. Use `python -m pythonlean.extended examples/effects.py post > /tmp/Post.lean` followed by `lake env lean /tmp/Post.lean` for an isolated example. For the stronger source-string path use [textcert](text.md).

The general runner loads only pinned isolated definitions. Module initialization and argument defaults are outside the experiment. The harness supplies all arguments, erases annotations on the replay definition, binds a whitelist of library names and records observable argument contents. It is not a sandbox for untrusted programs. Fresh names, builtin types, exception classes and closed-world bindings must be checked independently. Run no unreviewed input via the replay harness.

[Directed tests](../pythonlean/effect_checks.py) exercise 22 programs on 361 calls outside the panel. Checks include ties, signed zero, subnormals, large integer comparisons, NaN, infinity, aliased lists, dictionary ordering, writes before exceptions, helper return aliases, stepping slices, loop control, recursion and a class method. Integer conversion of finite binary64 values uses signed dyadic decoding. For round-to-integer, Lean proves error at most one half and an even answer at equality, relative to the decoded ratio. Bit extraction and host floating-point operations remain trusted. The integer proofs do not certify the complete IEEE-754 or Python math libraries.

[Single-feature removals](../artifacts/ablation.json) start from the 100 certified development subjects. Disabling the loop lowering loses 54 at the generation gate, string extensions 18, slicing 15, loop control 5, math 5, named mutation extensions 4, comprehension filters 3, helper linking 2 and handlers 0. Losses overlap. These are component dependencies, not independent marginal gains over the earlier compiler. The [synthesis ablation](synth.md) separately measures learned conjectures and proofs.

## Remaining semantic work

* The frozen compiler uses integer lists. The [later regression study](refinement.md) adds selected mixed lists and row updates. Dictionaries and plain records have scalar integer fields. Aliases are heap references, with backward input links for directed tests. Nested objects, general classes, descriptors, arbitrary iteration protocols, returned identity, external callbacks and side-effecting callees require further work. General recursive calls with mutable objects can still stop internally. The automatic benchmark does not generate alias graphs.
* Calls use at most eight acyclic helper levels. Self-recursion has depth 128 in replay, loops have 1,024 iterations, and some primitives have explicit size caps. Resource failures are distinguishable from Python exceptions. Catch handles selected class tags, without general hierarchy resolution, exception objects, finally blocks or tracebacks.
* ASCII-specific library models reject many Unicode operations. Imports, operator overloads, dynamic dispatch, decorators, comprehensions over nested containers and package state are major sources of rejection. The compiler may accept terms whose dynamic types later violate primitive contracts. Enumeration of all unsupported inputs is incomplete.
* Generated proof checks have zero inference calls or inference charges and require no per-program edits during replay. Agent development and independent formalization tokens, costs and human time were unmetered. Hardware charges are unknown. A supervised experiment on a new blind project split with matched properties, budgets and intervention logs is required before making a leadership claim.

