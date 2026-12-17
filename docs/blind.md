# Translation on four new production packages

[Protocol freeze](https://github.com/ANRGUSC/python-lean/commit/23fdeb2bcccbe4dd6a127a4e63dda385963c0a5d) · [Compiler lock](https://github.com/ANRGUSC/python-lean/commit/c65628559a6380ebcb0c25705f8ea10aa97e0475) · [Seven jobs](https://github.com/ANRGUSC/python-lean/actions/runs/50107751375) · [Paired rows](../artifacts/blind/workers.json.gz) · [Summary](../artifacts/blind/summary.json)

We fixed four package roots and the inclusion rule before fetching the targets for this experiment. All 816 declarations in 43 Python files count, including methods, decorated definitions, asynchronous functions and nested definitions. These public projects were held out from development in this round. Prior model exposure cannot be excluded. The four selected projects are a convenience sample. The results do not estimate coverage of arbitrary Python repositories.

## Frozen scores

| Package | Definitions | Earlier | Python–Lean | PastaLean | Leanfran | Earlier gated | New gated |
|---|---:|---:|---:|---:|---:|---:|---:|
| MarkupSafe | 53 | 1 | 7 | 0 | 0 | 0 | 5 |
| attrs | 215 | 9 | 15 | 4 | 0 | 9 | 15 |
| more-itertools | 280 | 19 | 19 | 9 | 0 | 19 | 19 |
| Requests | 268 | 18 | 23 | 5 | 0 | 13 | 18 |
| **Total** | **816** | **47** | **64** | **18** | **0** | **41** | **57** |

The first four tool columns count named definitions accepted by Lean in this harness. The last two add the respective Python–Lean input gates to checked command translations. Of the 57 new gated results, 51 are methods, two are nested and only four are at module level. Neither the receiver invariant nor the closure environment follows from translating a function body. Preprocessing preserves the isolated declaration AST, including decorators, while discarding imports and surrounding definitions. This deliberately tests standalone translation. Whole-project users of these systems may see different results.

The new compiler supports additional positional parameters, simple interpolated strings, lazy boolean expressions and selected string and dictionary operations. The most frequent first failures include 148 signatures or decorators, 55 expression statements, 55 nested scopes or assignment expressions and 49 dynamic callees. There were 752 rejected definitions. The remaining work includes Python binding and object dispatch, effectful library calls, exceptions, iterators and aliases. Floats and general heap semantics remain open.

## Resource measurements

| Translator | Seconds | Peak MiB | Tool errors |
|---|---:|---:|---:|
| Earlier | 1.438 | 805.7 | 0 |
| Python–Lean | 1.727 | 809.9 | 0 |
| PastaLean | 1961.168 | 15079.2 | 7 |
| Leanfran | 0.959 | 60.3 | 3 |

Elapsed seconds cover worker execution after setup. Peak MiB is sampled process-tree RSS, which can count shared pages more than once. PastaLean uses a built command backend in strict mode and checks each generated definition separately. Its times sum four concurrent project jobs and its peak is the largest shard peak. Python–Lean checks batches against prebuilt modules. Leanfran rejected 267 declarations at the adapter, rejected 546 at translation and recorded three tool errors. Its short runtime reflects early rejection. Different batching, runtime libraries and Lean releases preclude a fair speed ranking.

## What the comparison establishes

Python–Lean led on all four packages under this endpoint. Five declarations elaborated in both Python–Lean and PastaLean, 59 only in Python–Lean and 13 only in PastaLean. Combining the two observed success sets would still cover only 77 of 816. PastaLean had 167 translation rejections, 623 unsuccessful Lean checks, seven tool errors and one unrecognized declaration. The unsuccessful checks group failures including possible timeouts and resource exhaustion. The archive lacks individual Lean diagnostics, so attributing all 623 to unsupported syntax would be unjustified.

In the [earlier 200-function evaluation](competitors.md#common-elaboration-endpoint), PastaLean led 52 to 37. Keep both studies separate. For a mathematical comparison see the [Nagini and ESBMC controls](production.md#matched-finite-verification). For [SAGA](ledger.md) the unit of evidence is a returned schedule on a particular graph.

After opening the test set we replayed 1,159 directed calls on the four gated module-level definitions. One exhausted the translation's iteration budget. The [new full-file scan and two exact-source proofs](production.md) build on those observations. They do not change the frozen table. Future estimates of generalization require fresh projects.

## Reproduce

Use the [pinned source list](../benchmark/blind/repos.json) and [workflow](../.github/workflows/blind.yml) at the compiler lock to rebuild the workers. Its setup installs the pinned translator revisions and uses Lean 4.36.0 for this project and Leanfran, and 4.37.0-rc2 for PastaLean. No model calls or per-item edits occur during evaluation. Development effort, tokens and monetary cost were unmetered.

```sh
python -m pythonlean.blind current all
python -m pythonlean.blind packages all
python -m pythonlean.blind leanfran all
# Use the PastaLean toolchain for these four jobs.
for shard in 0 1 2 3; do python -m pythonlean.blind py2lean "$shard"; done
```

On the reporting revision, run `python -m pythonlean.blind_report` to check all archived rows against each other, the summary and the dashboard. The [digests](../artifacts/blind/digests.json) identify the original GitHub artifact ZIPs. To rebuild in a disposable checkout, supply `--archive PATH` pointing to the seven extracted JSON files. This replaces the local archive, summary and dashboard data. Timing fields will vary.
