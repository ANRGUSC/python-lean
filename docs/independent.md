# Direct Lean translation by a separate agent

A separate LLM agent read the five nominated development entries and the corresponding unmodified Python files at revision `9059f70e80e3be3c987b9e7c20d63f5053b0d440`. It wrote the functions and proofs by hand, using Lean's standard library. It received the requested theorem statements and did not inspect project translations, prior solutions, other agents' outputs, or held-out routines. The agent selected no tasks of its own. This is a small, targeted comparison on known tasks. It cannot estimate generalization or the success rate of an automated translator.

## What the proofs cover

| ID | Translation and proof |
| --- | --- |
| p036 | Keeps the negative-position branch and integer division. Proves the ValueError case and the successor identity for all natural indices. |
| p053 | Splits on zero and multiplies by the recursive result on successors. Proves equality to integer exponentiation for all natural exponents. A second implementation with finite stack fuel agrees for fuel greater than the exponent and raises RecursionError on all negative exponents. |
| p056 | Checks negativity, then integer truthiness. Proves both bounds of the interval from −1 to 1. |
| p052 | Rejects booleans and other non-integers. Performs the mask on a signed integer reduced to its low bit. Proves period two on integers. |
| p002 | Keeps the initial conditional swap and repeats the remainder test until zero. A decreasing positive divisor proves termination. Proves equality to Nat.gcd for positive inputs. |

The Lean theorems concern these hand translations. They do not establish universal equivalence with the Python interpreter. The low-bit encoding relies on the meaning of Python's signed bitwise mask. The stack model uses the interpreter recursion limit as fuel, without accounting for existing frames. It can disagree near the limit. Exception comparisons use classes only. The GCD translation excludes zero and negative operands. The signum translation excludes floats and lists.

## Observed results

Lean 4.36.0 checked all five tasks. The eight axiom reports list only Lean's standard `propext`, `Quot.sound` and `Classical.choice`. No additional assumptions or proof placeholders were introduced. CPython 3.13.18 matched Lean on 22 of 22 integer calls, including ValueError and RecursionError. Both implementations rejected the extra boolean parity input with TypeError. These few cases omit the initial GCD swap branch, negative parity inputs and many other behaviors.

Wall time from starting inspection to the final checked replay was about 348 seconds, including coding, experimentation and concurrent queue waits. The final replay waited 105.99 seconds for the lock. It used 1.75 seconds excluding that wait, including 1.64 seconds in Lean, with 495,248 KiB peak child RSS and 14,492 KiB Python peak RSS. The earlier replay before warning cleanup waited 133.67 seconds and took 23.91 seconds excluding the wait. These waits overlapped and should not be added. Machine load and cache state varied across runs.

## Replay

From the project root with Lean and Python on PATH, run `python -B comparison/independent.py`. The script checks the source hashes, executes the pinned functions, and appends observations and axiom reports to the Lean source in memory. Lean checks the combined input with one worker. The archived run in `artifacts/independent.json` (replay writes `results/independent.json`) records every call, exception or typed result, elapsed seconds and peak resident memory. Boolean input to parity is reported separately because Python bool is a subclass of int. Four float inputs and one list input to signum are recorded as unsupported.

The replay separates the wait for the shared Lean lock from elapsed checking time. The resource readings are Linux peak RSS in KiB for the Python process and its largest individual child, measured separately. They exclude earlier development checks. During development a first standalone Lean check took roughly 100 seconds under heavy concurrent activity. The portion due to memory contention could not be isolated. Token counts and cost were unavailable.
