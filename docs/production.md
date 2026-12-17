# From a package checkout to a checked result

## Run a source scan

After the [normal bootstrap](../README.md#reproduce), build the proof library once. From the project root, pass a Python file or tree and a fresh output directory.

```sh
lake build PyLean
python -m pythonlean.verify examples/arithmetic.py --out results/arithmetic-scan
python -m pythonlean.verify /path/to/package --out results/package-scan
```

Each declaration has a report.json entry with its file digest, line, attempts and successful theorem names. Inspect the adjacent .lean files and logs. The exit status is 2 for incomplete source coverage, including unreadable files. The command is designed for reviewed code. It reads every .py under the requested root. It never imports the target package or calls its functions. It can construct stripped definitions to check signatures and invokes Lean on generated code. Use an isolated worker for untrusted code. The per-candidate Lean timeout defaults to 120 seconds.

* The **exact** column requires Lean to accept a specific source span in its own restricted semantics. Supported routes handle pure integer expressions, one- and two-register loops and canonical string replacement chains. Some routes also prove a mathematical postcondition. A successful parser witness alone receives no property credit.
* The **command** column is separate. Lean proves an equality from the generated state machine through the continuation compiler, with shared primitive contracts. The input gate checks supported annotations, full-arity calls and isolation. Untyped arguments, class invariants, binding and the heap still need evidence. A method declaration with a receiver named self does not establish Python class semantics. The tool keeps methods and nested declarations in the denominator even when only a body can be translated.
* The scanner works on isolated declarations with limited access to same-file helpers and constants. Running it over a repository inventories coverage. It does not compose a theorem about module initialization, linking or the package as a whole.

The [full-module replay](../artifacts/blind/inventory.json.gz) after evaluation covers all 816 declarations in 43 files. It produced 67 command-level proofs and two exact-source results. Run `python -m pythonlean.scan_panel` once with no existing results/scan directory. The replay compares every checked theorem and input hash. File context and new proof routes differ from the [frozen experiment](../benchmark/blind/README.md).

## Two exact-source applications after evaluation

[MarkupSafe](https://github.com/pallets/markupsafe/blob/4e111271b1494995708a9e878a10829b5e10c7ba/src/markupsafe/_native.py) applies five consecutive string replacements. [The generator](../pythonlean/replacecert.py) proposes a table by running each rule on a single character, including its effects on earlier replacements. Lean reconstructs the complete function string using a narrow concrete syntax, validates the table and [proves one-pass fusion](../PyLean/Replace.lean) by induction on arbitrary lists of characters. It automatically proves absence of the two angle brackets and the two quotes from the output. Ampersand is deliberately excluded from these claims. The independent [application specification](../PyLean/EscapeSpec.lean) checks all five literal expansions, preservation of every other character and a length between one and five times the input length. This covers the plain Python helper on ordinary strings representable as Lean characters. It excludes subclass dispatch, the C accelerator and application-level use.

[more-itertools](https://github.com/more-itertools/more-itertools/blob/a54fa18cd4c8be04382216eb026ec686fda69e3d/more_itertools/more.py) computes subfactorial using two mutable locals. The [parser](../PyLean/PairLoop.lean) accepts the original LF-separated lines, including the docstring, and requires two ordered assignments. It rejects embedded LF characters. The reference folds an explicit integer range. The target uses a terminating stream with two separately compiled expressions. The second sees the updated first value. A general induction proves equal results, including errors. The [search](../pythonlean/paircert.py) samples 15 terms with a polynomial evaluator and fits small integer coefficients for a second-order recurrence. Lean must then establish a two-step identity for arbitrary states, the initial values and the prefix invariant.

The inferred recurrence is D(0) = 1, D(1) = 0 and D(n+2) = (n+1)(D(n+1)+D(n)). [The independent specification](../PyLean/DerangementSpec.lean) is over natural numbers and also proves positivity from 2 onward. Negative inputs raise ValueError. The proof assumes standard range, exact unbounded integers and sufficient resources. A full combinatorial bijection with fixed-point-free permutations remains open. Independent enumeration of every permutation agrees for n from 0 through 9. The two exact-source routes together match [506 directed calls](../artifacts/production/checks.json) and reject altered replacement and recurrence proofs. The relationship of the two formal grammars to the full CPython interpreter remains external.

## Frozen target replay

All four isolated, module-level, gated functions were selected. The other 53 gated definitions are methods or nested declarations. The [runner](../pythonlean/frontier.py) checks frozen target digests and compares values, input states and exception classes. The generated [command proofs](../PyLean/PackageFunctions.lean) include separate [application lemmas](../PyLean/PackageContracts.lean) for attrs formatting, independence of its third argument, and empty Requests headers.

| Helper | Calls matching CPython |
|---|---:|
| MarkupSafe escape | 400 / 400 |
| attrs formatting | 40 / 40 |
| more-itertools subfactorial | 36 / 37 |
| Requests unquote_header_value | 682 / 682 |

The [archived discrepancy](../artifacts/production/frontier.json) at 1,024 exhausts the frozen loop budget. The source performs 1,025 iterations. The verified stream returns the same integer as Python on that input. The 400 MarkupSafe probes and several integer calls overlap the exact-source study. These are directed regression tests. No held-out fidelity rate is inferred.

## Matched finite verification

[The dedicated comparison](https://github.com/ANRGUSC/python-lean/actions/runs/50112024179) checks the same nine exact values for n from 0 through 8, then changes only the final expected value from 14,833 to 14,834. All inputs come from exhaustive permutation counts. Each fresh process gets two logical CPUs, 120 seconds and a sampled 2,048 MiB process-tree RSS ceiling. Setup, input generation and the shared compiler library build are excluded. Each Lean invocation rechecks the source and the generated induction. ESBMC receives typed Python with assertions and unwind 16. Nagini receives typed Python, an explicit nonnegative domain assertion in place of the unreachable exception, and finite prefix invariants derived independently from the oracle. A second Nagini arm normalizes the range into a while loop with an explicit counter. This additional edit is outside the frozen translation experiment.

| System | Correct / false goal | Seconds, correct / false | Peak MiB, correct / false |
|---|---|---:|---:|
| Python–Lean | proved / unproved | 1.214 / 1.145 | 953 / 953 |
| Nagini, annotated for | unproved / unproved | 17.357 / 15.877 | 961 / 841 |
| Nagini, adapted while | proved / unproved | 14.335 / 14.395 | 770 / 692 |
| ESBMC | bounded pass / counterexample | 1.181 / 1.041 | 161 / 162 |

[Initial results](../artifacts/production/initial.json) include both Lean memory-limit failures and Nagini frontend crashes on the bare raise statement. [The successful rerun](../artifacts/production/comparison.json) uses the same budgets with direct validation of source lines in Lean. These measurements include tool startup. One small problem with different proof assistance cannot establish a speed ranking. Use the [workflow](../.github/workflows/production.yml) to repeat every arm, including the false goals. No LLM calls or manual edits occur during replay. Design effort, model tokens and monetary cost were unmetered.
