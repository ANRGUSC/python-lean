# From counterexample to a kernel-checked contract

Run these commands after bootstrap. The Python step reads only the original development manifest. The Lean step is mandatory for a proof.

```sh
export PATH="$PWD/.deps/stateright-frontends/engine/target/release:$PATH"
python -m pythonlean.synth --check
lake build PyLean.SynthPower
python -m unittest discover -s tests -p test_synth.py
```

Omit `--check` to regenerate [the terms and proofs](../PyLean/Synth.lean) and the [search history](../artifacts/synth/search.json). The installed Nagini dependency provides the Z3 4.8.7 executable. The script uses the SMT-LIB interface and never imports Z3 into the Lean environment.

## Design

Eight deliberately selected development subjects test two conjecture families. The operator chooses the domain, the search family, the sequence index and a mathematical reference contract. The script derives the actual coefficients without access to that contract. For a two-input gate, learn its multilinear integer polynomial on bits. For a sequence, learn both its base value and its first difference as functions of the index and parameters. Inputs for the sum of an arithmetic progression cover both signs of the initial value and difference.

Each fit starts with one equation from the pinned Python function. Z3 searches for exact integer coefficients in [−8,8], adding linear terms and then pairwise interactions when the simpler grammar becomes inconsistent. It minimizes the absolute values of the highest-order coefficients first. Each candidate defines a Boolean proposition on every concrete probe. Property Scout proposes a global universality check, and Stateright-TL evaluates that check over a finite graph with each probe as a terminal root. A replayed violation feeds the responsible observation back to Z3. An inconsistent class is recorded explicitly. The history records the rejected expression, input, prediction and actual reference quantity. Repeated proposals that violate a training equation stop the search.

For the two larger sequence subjects, `k` counts steps after the first valid input. The polygonal number starts at zero with increment `1 + (sides − 2) k`. The arithmetic sum starts at `a` for one term with increment `a + (k+1) d`. A generated induction proves that the implementation's integer numerator changes by twice this increment. The proof transports that invariant through floor division by two, even for negative dividends. An independent equality check ties the inferred recurrence to the declared mathematical contract. The gate proofs exhaust both input bits in Lean and then verify the resulting polynomial against the intended Boolean connective.

## Evidence and limits

The seed-only variant accepts 0 of 8 whole contracts, the affine variant accepts 1, and the interaction grammar accepts 8. These are prefix ablations of the same search with the same probes. Removing feedback stops after the first proposal in each fit. The affine run stops before introducing pairwise products. The full run records 24 counterexamples to candidate formulas. These are discovery errors, not defects in the original routines. Expanding degree is particularly useful on this deliberately interaction-heavy selection. No inference about an unseen population or the causal advantage of Scout over direct enumeration follows.

The three sequence theorems cover arbitrary natural indices with the stated offset, all integer side counts at least three, or arbitrary signed integer progression parameters. The five bit-gate theorems cover all four pairs of integer bits. Results outside those domains are unspecified. The generated terms are ordinary outputs of the Python–Lean compiler. The kernel proves the learned law about the interpreted term and transfers it to the actual compiled term. Extracting that term from Python and interpreting its primitives remain trusted. Successful search alone produces no proof. If a fitting polynomial happens to agree on every sample yet violates the theorem, Lean must reject the proof.

The manually authored [halving proof](../PyLean/SynthPower.lean) is a separate control. It reasons directly about the compiler-generated exponentiation-by-squaring routine p015. For integer base `a`, nonnegative exponent `n` and `n < 2^d`, budget `d+1` suffices to obtain `a^n`. It is excluded from all automatic synthesis statistics.

## Additional checks

Run `python -m pythonlean.synthbench` to measure regeneration and re-elaborate both Lean modules in an isolated directory. Dependencies must already be built. The command then deliberately changes the XOR interaction coefficient from −2 to −1 while preserving the actual program and the reference contract. The resulting equality at input (1,1) is false. The run requires Lean to reject the mutation. Measurements in `results/synth_timing.json` exclude dependency acquisition, human design, and the negative-control runtime. Timing uses the existing 10 ms process-tree RSS sampler, which can double-count mappings and miss transient peaks.

The [first attempt](../artifacts/synth/first-run.json) exhausted 240 seconds while rebuilding the entire mutated file. The [isolated rerun](../artifacts/synth/timing.json) rebuilt the valid modules, then submitted just the modified XOR theorem and reference check against the existing compiled definitions. Lean rejected the incorrect coefficient. Search and replay took 5.554 s (67.3 MiB sampled peak RSS), the generated proofs 19.297 s (689.8 MiB), and the separate halving proof 8.360 s (699.5 MiB) on a contended host. These times exclude the deliberate failure.
