# Independent controls and paired observations

A successful parse, a compiled program, a matching test and a proof answer different questions. The [frozen panel](../benchmark/panel/README.md) gives the systems common subjects. The [records](../artifacts/competitors/) preserve rejections, execution limits and the distinction between those outcomes.

## Findings on the frozen panel

The [translator and Nagini run](https://github.com/ANRGUSC/python-lean/actions/runs/50033259327), [ESBMC run](https://github.com/ANRGUSC/python-lean/actions/runs/50033150645) and [Transfer run](https://github.com/ANRGUSC/python-lean/actions/runs/50033794810) used dedicated workers. [Raw control results](../artifacts/competitors/actions/) include the [archive digests and exact commits](../artifacts/competitors/actions/provenance.json). The first local runs remain available [separately](../artifacts/competitors/), including all timeouts. The following table reports the dedicated workers. Each cell gives **outcome · seconds · peak RSS in MiB**.

| Endpoint | Development | Evaluation | HumanEval |
|---|---:|---:|---:|
| PastaLean named IR | 760/800 · 6.43 · 51 | 188/200 · 1.70 · 47 | 164/164 · 0.74 · 40 |
| PastaLean backend elaboration | 193/800 · 1,553.29 · 14,995 | 52/200 · 398.59 · 14,935 | 131/164 · 359.42 · 13,528 |
| Leanfran elaboration | 6/800 · 4.68 · 544 | 1/200 · 1.44 · 537 | 4/164 · 1.71 · 534 |
| Nagini translation failures | 12/12 · 68.37 · 484 | 12/12 · 91.11 · 485 | 3/3 · 11.40 · 238 |
| ESBMC bounded failures | 4/12 · 37.89 · 1,180 | 1/12 · 12.04 · 163 | 1/3 · 72.65 · 1,957 |

The PastaLean frontend and Leanfran adapters reproduced every per-routine record across hosts. Leanfran's adapter rejected 347 development, 85 evaluation and zero public declarations. Its translator rejected another 447, 114 and 160 respectively. In development, 185 adapter failures involved decorators or generic parameters and 104 involved external annotations. Leading translator diagnostics included unsupported calls (119). A richer adapter could change these counts. The 948/1,000 named PastaLean IR nodes do not demonstrate executable coverage.

The [ID-level comparison](../artifacts/competitors/overlap-extended.json) pairs Python-Lean Transfer's certified-declaration endpoint with Leanfran's elaboration endpoint. Transfer covered more declarations under this setup. The systems still have complementary support.

| Split | Both | Only Transfer | Only Leanfran | Neither | Same input probes |
|---|---:|---:|---:|---:|---:|
| Development | 6 | 94 | 0 | 700 | 15 |
| Evaluation | 0 | 25 | 1 | 174 | 0 |
| HumanEval | 2 | 67 | 2 | 93 | 12 |

All 27 common calls agreed with CPython on the fields each adapter checked. **No held-out call was tested by both**, so the data cannot establish a comparative fidelity advantage. Leanfran alone elaborated the nested-list routine `index_2d_array_in_1d` and the public `sum_product` and `filter_by_substring` solutions. The replay adapter could not encode their examples. Transfer rejected their nested-list input, tuple result and list-of-strings input respectively.

Nagini verified the added signum postcondition and left the false upper bound unproved. Both triangular-number variants failed translation with an unsupported builtin. Nagini flagged the GCD remainder precondition and ESBMC identified uncaught division by zero. This positive control is separate from the 27 sampled declarations. The sampled Nagini runs all failed translation, often because required imports or peers were absent.

ESBMC reported 19 tool errors and two timeouts across the 27 samples. Of six bounded failures, three report unsupported operations. One flags the documented `ValueError` for nonpositive input to `next_power_of_two` (`e0070`). Transfer reproduced all seven examples including that exceptional behavior. For `d0701` and `h0163` the captured property field gives a caller location only. Neither is credited as a discovered defect. The contended local machine saw four bounded failures and 23 tool errors, including several killed processes. Its Nagini panel produced 20 translation failures and seven timeouts. This variability is why process outcomes are archived by host.

## Common elaboration endpoint

The [complete PastaLean backend](https://github.com/ANRGUSC/python-lean/actions/runs/50033259327/job/154236206297) built with its pinned Lean 4.37.0-rc2 and Mathlib. The adapter ran all 1,164 definitions. It required a named definition, successful elaboration of the exact generated Lean text and passage through a placeholder filter. Among the 200 evaluation cases, 52 elaborated, 118 failed the Lean check, 18 failed translation and 12 produced other errors. Of those 12 exceptions, 11 were NotImplementedError and one TypeError. All 52 elaborations came from TheAlgorithms. On the 380 production-library functions in development and evaluation combined, it elaborated five Pydantic and one NetworkX definition. The frontend's 948/1,000 figure therefore strongly overestimates backend coverage.

We ran a **post-hoc, definition-only comparison** with the frozen Python–Lean Extended generator. For each split, the [runner](../pythonlean/elaboration.py) requires every emission decision to match the frozen record. It then elaborates every emitted declaration, including declarations outside our input domain. All emitted declarations elaborated. This weaker criterion does not change any of the frozen results. The [joined record](../artifacts/elaboration.json) gives the following intersections.

| Population | PastaLean | Python–Lean | Leanfran | Both PastaLean and Python–Lean | PastaLean only¹ | Python–Lean only¹ | Neither¹ |
|---|---:|---:|---:|---:|---:|---:|---:|
| Development | 193 | 133 | 6 | 103 | 90 | 30 | 577 |
| Evaluation | 52 | 37 | 1 | 29 | 23 | 8 | 140 |
| HumanEval | 131 | 76 | 4 | 73 | 58 | 3 | 30 |

¹ The last three columns compare the first two systems. At this endpoint PastaLean covers the most subjects in every population. On evaluation, eight Python–Lean declarations and 23 PastaLean declarations are unique to that system in the pair. Of 25 Python–Lean certificates that met our stricter gate, 23 also elaborated in PastaLean. We did not execute those PastaLean outputs against CPython. There is no evidence here for a comparative fidelity or mathematical verification advantage. Python–Lean can link selected helpers. The PastaLean harness passes isolated source strings. Versions, supported types and batching differ. The peak for PastaLean includes process-tree RSS during its per-file checks, with possible double counting of shared memory. It excludes the one-time build. The Python–Lean times in the transfer study include behavioral probes and cover only the gated batches. They cannot be interpreted as a speed ratio.

After bootstrap and `lake build PyLean.Extended`, run `python -m pythonlean.elaboration --check` to regenerate the paired counts and source digests. The desktop and mobile [dashboard](https://anrgusc.github.io/python-lean/) exposes the full split, both intersections and all backend statuses. The full backend results became available after the original compiler evaluation. The precommitted comparison harness and historical comparison reports remain unchanged.

## Matched integer specifications

We added a [paired supplementary experiment](../pythonlean/paired_laws.py) with four definitions in two already inspected development files. It uses one postcondition string per function and the same mutation, substituting z + 1 for z. Each contract specifies the exact result. For both heap children the index minus its offset equals twice the input. The parent z satisfies 2z < x ≤ 2z + 2. The grid key minus the column equals row times width times height. Each property has exactly one possible result for every mathematical integer input. The unmodified bodies give the expected result and violate their paired mutants on all 640 directed CPython inputs, comprising 625 grid cases and five per heap function.

On the [dedicated worker](https://github.com/ANRGUSC/python-lean/actions/runs/50041115541) both systems verified all four true specifications. Neither proved a false variant. The independent [local rerun](../artifacts/paired-local.json) agreed on every source digest, generated input and verdict. The [worker results](../artifacts/paired-laws.json) are from the matched-laws archive at commit 895fa2c, SHA-256 `33e090dfbd34a2f31d7588ef0dc34147bbf50b109225a00e44edc4aa72aeaef2`.

| Worker, four original definitions | True proved | False proved | Seconds, true | Peak MiB, true | Seconds, false | Peak MiB, false |
|---|---:|---:|---:|---:|---:|---:|
| Python–Lean | 4 | 0 | 11.263 | 1,139.5 | 11.466 | 1,138.1 |
| Nagini | 4 | 0 | 50.578 | 985.7 | 46.028 | 618.0 |

Each verifier ran in a fresh process for each specification with a 30-second limit. Times sum verification wall time and include process startup. Memory is the maximum sampled process-tree RSS. Setup and generating the inputs are excluded from the table. Individual generation times appear in the records. We alternated tools in a fixed order. JVM startup and the small arithmetic tasks make throughput extrapolation inappropriate. The Lean route validates exact text in the integer semantics and proves the source postcondition. Three functions use polynomial discovery and a supplied proof pattern. The fourth uses a supplied floor-division lemma. Nagini receives its postcondition inserted before the original return and uses its own frontend and solver. Semantics and proof machinery differ. The match is on the mathematical question, declared integer domain, inputs and time limit. The exercise measures verification with supplied objectives. It does not measure blind discovery, annotation cost, full package behavior or general leadership.

Run `python -m pythonlean.paired_laws --check` after bootstrap and `lake build PyLean.TextParse`. It compares verdicts and source and verifier-input hashes while keeping fresh timings separate. The [workflow](../.github/workflows/paired.yml) preserves every generated file and log.

### Equal resource limits

The first comparison capped the Nagini JVM at two processors and a 768 MiB heap, while Lean used its defaults. We retained it for provenance and repeated the checks with a common Linux CPU affinity, a 30-second timeout and a process-tree RSS watchdog of 2,048 MiB for both tools. The watchdog samples about every 10 ms. This is a sampled threshold, not a hard kernel memory limit. All child processes inherit the same two logical CPUs. No JVM-only limits were supplied. The wrapper, proof inputs and command order were otherwise unchanged.

| [Dedicated rerun](https://github.com/ANRGUSC/python-lean/actions/runs/50043846241) | True proved | False proved | Seconds, true | Peak MiB, true | Seconds, false | Peak MiB, false |
|---|---:|---:|---:|---:|---:|---:|
| Python–Lean | 4 | 0 | 9.890 | 1,141.5 | 9.869 | 1,140.1 |
| Nagini | 4 | 0 | 41.689 | 957.9 | 39.971 | 1,039.4 |

The [new records](../artifacts/paired-balanced.json) come from commit 9e8b2ee and matched-laws archive SHA-256 `62d99ec042e243abe9c75b2d8e39b7d80f19b913a5b93b182500488638626e2d`. Every input hash and verdict agreed with the first worker. The [shared local machine](../artifacts/paired-balanced-local.json) recorded a timeout for Nagini on the right-child mutant. The verdict check failed as intended. This trial remains inconclusive for that mutant. Both tools proved all four true goals locally. The dashboard presents the dedicated rerun. The workflow requires the same verdicts and matching input hashes for both systems, including on all four false statements. Run `python -m pythonlean.paired_laws --balanced --check` on Linux with taskset available.

## What was compared

| Control | Inputs | Endpoint | What it cannot establish |
|---|---|---|---|
| PastaLean frontend | All 1,164 declarations | The strict frontend returns JSON containing the named function | Elaboration, execution or any theorem |
| PastaLean backend | Separate job with the same panel | The strict API translates the function and the returned Lean file elaborates | Source preservation or application correctness |
| Leanfran | All 1,164 declarations | Emitted definition elaborates against the upstream runtime. A second pass evaluates compatible calls | Correctness on untested inputs, mutation or aliasing |
| Nagini | Three declarations per project per split, plus named controls | Type checking, translation and the verifier's verdict on supported obligations | An unstated mathematical contract |
| ESBMC | The same sampled declarations and a shared GCD control | A bounded check with unwind 16 and the default solver | Unbounded correctness or a bug merely from a failure status |

The first 1,000 functions are the development and evaluation panel. The 164 HumanEval canonical solutions are a separate public benchmark. Prior exposure during pretraining remains possible. All workflows use the digest-checked manifests. To check that the adapters and split lock match the frozen run, use `sha256sum -c artifacts/competitors/frozen.sha256`.

The control runners extract a function's original source lines, starting at its first decorator. They supply no surrounding module, external symbol table, project helpers or missing type annotations. A rejected declaration remains in the denominator. Python-Lean Transfer can link same-file helpers and model selected imports. It validates a separate annotation grammar and loads copies without defaults or annotations for replay. A missing imported name in these controls says little about a tool's ability to verify an appropriately packaged project.

### Translation controls

* [PastaLean](https://github.com/siddhartha-gadgil/PastaLean/tree/cb7bae468344cf75178723e8fdf02c96ab4e3218) provides a JSON frontend, Python API and separate proof-oriented and executable representations. We call `translate_to_json(..., best_effort=False)` directly. The full job uses `Session(target="command", mode="run", best_effort=False)`, one backend per split, and upstream `compile_check` on the returned text. It passes source strings without a path, so file-dependent inference may be weaker. It excludes degraded output, placeholders, proof holes and unrecognized declaration names. No LLM redesign pass, annotation pass or twin-equivalence check runs. The local build stopped at the Mathlib fetch. The dedicated worker completed all three splits with the pinned upstream toolchain. The adapter checks elaboration only.
* [Leanfran](https://github.com/conao3/lean-leanfran/tree/6a3027e41fe2cdf86f70692b8a36e4648aff955a/langs/Python) supplies the real `Fn`, `Translator.definition` and `LeanPythonLib/Py.lean` runtime. We use the Python-to-Lean path directly with this repository's Lean 4.36.0, while upstream pins 4.35.0. The harness binds an isolated function with restricted builtins, reviewed annotation syntax and literal defaults. It rejects decorators and unsupported signatures before invoking the translator. Those failures are labeled separately. Bundles receive 90 seconds per Lean invocation and are bisected after a failed check. Replays run in a second elaboration so a probe error does not invalidate a checked definition. No upstream CLI project or user-supplied Lean specification is assumed.
* Only supported positional calls enter the Leanfran replay. Inputs retain their concrete types, so an integer is never silently converted to a float. Returns are compared as booleans, integers, binary64 bit patterns or lists of integers. Exceptions use the class name. Strings are supported as inputs only. A typed probe can still fail to elaborate. A missing result, unobserved value or timeout cannot earn a match. This endpoint discards argument poststate. Transfer compares result or exception **and** observable argument state and supports string returns. The [audit](../pythonlean/compet_audit.py) reconstructs eligible probe IDs, checks generated declaration digests and pairs only calls present in both runs. It records the two observations independently.
* [PySem](https://arxiv.org/abs/2612.07467) provides a useful design reference for relating a succession of Lean interpreters to an executable Python semantics, alongside separate empirical comparisons with CPython. No PySem interpreter is invoked here. These controls make no equivalence claim against it.

### Verifier controls

For each project and split, sort IDs by the SHA-256 digest of `nagini-v1:` followed by the ID. Take the first three. The two verifier drivers use byte-identical snippets from these 12 development, 12 evaluation and 3 public cases. Each process has a 30-second wall budget, including startup. Each verifier receives the declaration without manual adaptation. Neither verifier is given an inferred precondition or invariant on the sampled cases.

[Nagini 1.3.1](https://www.pm.inf.ethz.ch/research/nagini.html) calls Viper. A successful verdict on an unannotated snippet concerns only generated obligations. Two *additional* annotated controls preserve the original computational bodies. For `p036` a nonnegative index must satisfy `2 * result == position * (position + 1)`. At position 0 the offset-by-one mutant is false. For `p056` the range is −1 to 1, and at input 1.0 the mutant upper bound 0 is false. The original float annotation stays in place, so this differs from an integer-only theorem. A translation failure or timeout on either half of a pair leaves the comparison unresolved.

[ESBMC 8.9](https://github.com/esbmc/esbmc/releases/tag/v8.9) receives `esbmc file.py --function name --unwind 16`, following the [Python frontend documentation](https://esbmc.github.io/docs/python/usage/). A failure may reflect reaching an unsupported method, an intended exception or a real violation. Inspect `property`, `diagnostic` and the exit code before interpreting the status. The separate legacy `p002` GCD control reproduces an uncaught `ZeroDivisionError`, independently reachable with `(7, 0)`. The positive control checks the tool chain and is outside the panel sample.

### Cost and trust

The drivers run without model requests, API charges or per-case human intervention. Development labor, setup, compute price, earlier model usage and prompt tokens are unmetered. On Linux the runners poll process-tree RSS about every 10 ms, sum RSS across processes and keep the observed maximum. This can miss short peaks and double-count shared mappings. Translation jobs measure a whole split including Python startup, Lean and replay. Verifier times sum individual invocations and exclude sampling, memory-pressure waits and environment setup. A signal or timeout is never a success. Local runs used a contended machine with intermittent resource pressure. The [local provenance](../artifacts/competitors/provenance.json) includes a repeated contract run. Both local attempts timed out on all four annotated controls. Timings cannot support a speed ranking.

The trust boundary includes the upstream parsers, Python and Lean runtimes, type models, solver stack, harness, isolation choices and selected library models. The control runs do not produce kernel-checked mathematical theorems. The independent verifier controls test distinct safety properties. A fair mathematical ranking still needs matched contracts, agreed domains and resource budgets on complete projects.

## Reproduction

Use a clean checkout, a CPython 3.13 virtual environment, Java 21 and the Lean toolchain in `lean-toolchain`. The setup module creates Git checkouts in `.deps` and verifies existing Git pins. Existing source archives without Git metadata should be compared against those clean checkouts before use.

```bash
python -m pip install -r requirements.txt
python -m pythonlean.compet_setup
sha256sum -c artifacts/competitors/frozen.sha256
python -m unittest discover -s tests -p 'test_compet*.py'
for split in dev eval humaneval; do
  python -m pythonlean.competitors "$split"
  python -m pythonlean.compet_contracts nagini "$split"
done
python -m pythonlean.compet_contracts nagini contracts
python -m pythonlean.compet_contracts nagini gcd
```

With elan selecting the correct toolchain in each directory, use the full upstream [install procedure](https://github.com/siddhartha-gadgil/PastaLean/blob/cb7bae468344cf75178723e8fdf02c96ab4e3218/README.md#install) for the backend.

```bash
(cd .deps/PastaLean && lake exe cache get && lake build)
for split in dev eval humaneval; do
  python -m pythonlean.competitors "$split" --method py2lean
done
```

The [ESBMC workflow](../.github/workflows/esbmc.yml) gives exact Linux download, SHA-256 checks and extraction instructions. With that executable on PATH, run the following.

```bash
for split in gcd dev eval humaneval; do
  python -m pythonlean.compet_contracts esbmc "$split"
done
```

The [other competitors workflow](../.github/workflows/competitors.yml) uses four isolated workers, including a dedicated Mathlib and PastaLean build. Both workflows permit manual dispatch, limit push triggers to the listed paths, request read-only permissions and upload raw reports. A failed backend build produces a log instead of a fabricated zero score. Output files go to `results/competitors`. Once Transfer and the controls have run, `python -m pythonlean.compet_audit --base results` validates and joins those reports. Omit `--base results` to inspect the archived comparison.
