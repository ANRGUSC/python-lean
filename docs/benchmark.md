# Reproduction and evidence

[Dashboard](https://anrgusc.github.io/python-lean/) · [Manifest](../benchmark/manifest.json) · [First evaluation](../artifacts/frozen/) · [Regression](../artifacts/regression/) · [Model assumptions](framework.md)

## Study design

The [sampling script](../benchmark/freeze.py) works on [TheAlgorithms/Python at 9059f70](https://github.com/TheAlgorithms/Python/tree/9059f70e80e3be3c987b9e7c20d63f5053b0d440). It selects public, annotated, undecorated functions with one to four arguments, scalar or integer-list annotations, and at least one short literal invocation in a doctest. Examples can violate the annotations. The runner preserves such inputs. A single seeded shuffle and category quotas selected 120 different source files. A final permutation gave 96 development and 24 evaluation routines. No routine moved after selection.

The corpus includes 46 mathematics, 22 physics, 15 bit manipulation, 10 dynamic programming, seven Boolean algebra, seven conversion, five sorting, five search and three divide-and-conquer routines. These are educational implementations in one upstream repository. The sample favors short functions with runnable examples. It does not estimate coverage of PyPI, production services or arbitrary dynamic Python.

| Chronology | Immutable record |
| --- | --- |
| Freeze split before compiler development | [abcb57a](https://github.com/ANRGUSC/python-lean/commit/abcb57a292cf3316843b998c5afe9e60d4ecdb07) |
| Freeze compiler and harness before evaluation | [ea23dea](https://github.com/ANRGUSC/python-lean/commit/ea23dea5c6588d7b35b926486838e7d40f0c6689) |
| Store original outcomes and four differences | [4e4e4c5](https://github.com/ANRGUSC/python-lean/commit/4e4e4c501c5c1a91ec9d3694b8983468f838eb0b) |
| Refine arithmetic and tuple semantics after evaluation | [4cab224](https://github.com/ANRGUSC/python-lean/commit/4cab22459dd12267c7d3d9b45c67a47ae2e3b91f) |

The manifest SHA-256 is `2549030bd646b6bb2c378f58946804f7f94a26934c0f84b4174f2794d41ab594`. The runner rejects changes to it or to selected source files. The split is public. There is no claim of model-training isolation. A new evaluation of future improvements needs fresh data.

## What was counted

* **Model preservation** requires a generated module to elaborate and print an allowed axiom report for its preservation theorem. All 77 emitted modules passed. Forty contain a for or while loop, five have direct recursion and four link a separate helper. Counts can overlap. None is a proof of the CPython interpreter.
* **Bounded agreement** requires a matching return value with type or exception class and matching input argument contents after the call. Binary64 values compare by bits. Model cutoffs never match. The runner uses up to eight literal examples per function. CPython executes the unchanged selected definition in a controlled namespace with required modelled globals and helpers. This excludes import-time effects. It checks actual outputs, without treating doctest expectations as specifications.
* **Application proofs** are counted separately. The generated corpus has [dedicated mathematical proofs](../PyLean/Applications.lean) for p036, p053 and p056. The three routines are all in development. The remaining 74 have no general application proof in this experiment. The [HEFT analysis](experiment.md), ETF and PEFT, arithmetic examples and synthetic effect tests are outside the 120.

| Development iteration | Checked translations | All calls agree | Calls matching | Rejected |
| --- | ---: | ---: | ---: | ---: |
| First pass | 49 | 39 | 201 / 220 | 47 |
| After fixing eager integer conversion and adding helpers and comprehensions | 65 | 63 | 301 / 307 | 31 |
| Frozen compiler | 66 | 65 | 312 / 313 | 30 |

[Iteration records](../artifacts/iterations.json) include the failed calls. The second pass incorrectly accepted nested integer lists. The final frontend rejects this shape and adds other supported cases. The denominator of 96 stayed fixed.

| Evaluation | Certificates | All calls agree | Calls matching | All examples including unsupported |
| --- | ---: | ---: | ---: | ---: |
| Frozen development | 66 / 96 | 65 | 312 / 313 | 460 |
| Frozen held out | 11 / 24 | 9 | 61 / 64 | 112 |
| Frozen combined | 77 / 120 | 74 | 373 / 377 | 572 |
| Later regression on same inputs | 77 / 120 | 76 | 376 / 377 | 572 |

The frozen results leave 43 routines and 195 of 572 examples outside the translator. Discover the reason for each in the [development report](../artifacts/frozen/dev/report.json) or [held-out report](../artifacts/frozen/heldout/report.json). Common reasons include unavailable module constants, nested containers, filtered generators, unsupported calls and inner definitions. Each rejection records the first blocking construct.

### Four disagreements

| Routine | Frozen observation | Resolution |
| --- | --- | --- |
| p053, recursive power | `power(2, -1)` raises `RecursionError` on CPython. The model exhausts its recursion fuel. | Retained difference. Lean proves exhaustion for every negative exponent at every finite depth and proves the correct nonnegative power with sufficient depth. |
| p111, multiplexer | Conversion of a tuple containing 1.1 into an integer vector raised a modeled type error. Python raises a value error after membership testing. | Preserve tuple element types during generator evaluation. |
| p112, velocity addition, two calls | Products near 10¹⁶ exceeded a conversion limit before true division. | Round the exact integer ratio once. Bitwise agreement was restored for both observations. |

The original four differences remain in the first reports. The changed [held-out terms](../artifacts/regression/Heldout.lean) are regressions. No post-evaluation result replaces the frozen score.

## Comparison controls

| Method | Attempted | Outcome and interpretation |
| --- | ---: | --- |
| Python–Lean | 120 | 77 certificates of the command compiler, including 11 held out |
| PastaLean | 120 | 120 strict JSON frontend successes. The full backend, elaboration and proof success were not measured. |
| Leanfran | 120 | 10 typed definitions emitted and elaborated against its Py library. 39 of 43 adapter-compatible return or exception comparisons agreed. Integer arguments coerced by the float signature of the determinant example explain all four type differences. The adapter does not compare heap state. |
| Nagini | 10 development | [Two successes](../artifacts/controls/nagini.json) on unannotated bodies, seven translation failures, one unproved remainder precondition on Euclid's algorithm. No injected functional postcondition. A separate [annotated argmin](../comparison/argmin.py) verifies. |
| Direct LLM transcription | 3 development | [Three manually written Lean functions and theorems](../comparison/Direct.lean) for triangular numbers, parity and sign. All 13 selected integer calls match. Zero generated source-preservation proofs. |

These checks have different scopes. They do not support a speed ranking, a comparison of whole-tool proof success, or an inference-cost comparison. Nagini and direct transcription are small, explicitly selected controls. No independent model was invoked or blinded. The assistant wrote the direct control before the generic compiler. Offline evaluation uses zero inference tokens and zero per-routine human edits. Authoring token usage and human authoring time were unavailable. The manifest criteria, semantics, theorem templates, control selection and debugging are development effort.

## Resources

One Linux x86-64 run with CPython 3.13.18 and Lean 4.36.0. RSS sums the process tree at approximately 10 ms intervals and can double-count shared mappings or miss short peaks. These are observations with a built project, excluding dependency acquisition. Compilation, differential calls and certificate checking share a process group per split. Durations are not statistical estimates.

| Stage | Seconds | Peak MiB |
| --- | ---: | ---: |
| Frozen development | 6.904 | 961.1 |
| Frozen held out | 1.777 | 888.2 |
| Combined translation controls, development | 12.944 | 639.7 |
| Combined translation controls, held out | 3.395 | 636.9 |
| Dual HEFT, Scout, ETF and PEFT | 14.993 | 946.8 |
| Direct Lean control | 0.880 | 870.5 |
| Ten Nagini controls | 95.275 | 900.1 |
| Regression, development | 5.883 | 963.4 |
| Regression, former holdout | 1.867 | 886.9 |

[Cold build](../artifacts/cold.json) · [Development](../artifacts/frozen/dev_timing.json) · [Held out](../artifacts/frozen/heldout_timing.json) · [Regression](../artifacts/regression/timing.json) · [Controls](../artifacts/controls_timing.json) · [Schedulers](../artifacts/schedules_timing.json). The two frontend controls share a stage. Per-function times appear in the control reports. Independent peak memory per frontend was not measured.

## Reproduction

Run [setup](../README.md#reproduce). Then use the targets below. The default checkout always evaluates the current code.

| Command | Work |
| --- | --- |
| `make bench` | Clean Lake, check generation, build, audit, test, check original HEFT, replay and run annotated Nagini |
| `make schedules` | Exercise both pins, mine guards, check generated goals, compare ETF and PEFT |
| `make development` or `make heldout` | Regenerate a split, execute Lean and CPython and run both translation controls |
| `make controls` | Execute direct and Nagini controls |
| `make corpus` | Run both splits and controls, compare reports ignoring time and check generated modules byte for byte |
| `make full` | All of the above plus module-by-module Lean kernel replay |

For the **first** evaluation check out the frozen compiler in a clean working tree at `ea23dea5c6588d7b35b926486838e7d40f0c6689`, bootstrap, run `lake build`, then `make heldout development`. Compare `results/{dev,heldout}/report.json` with the respective frozen reports on main. To recreate the corpus itself run `python benchmark/freeze.py | cmp - benchmark/manifest.json` after bootstrap. CI uploads fresh reports, generated code and control logs under `verification-results`.

The dashboard reads only local assets. Rebuild the data bundle with `python -m pythonlean.dashboard`, run `python -m pythonlean.dashboard --check` and open [site/index.html](../site/index.html) locally. GitHub Pages serves the contents of `site/` at the root of the `gh-pages` branch. Publish the complete directory together so code and metrics stay in sync.
