# Certificates tied to Python function text

The earlier integer path started from an expression tree built outside Lean. A mistaken expression tree could still pass its arithmetic proof. This path puts the complete string of each selected function definition in the theorem. Lean checks the string against an executable grammar and the proposed tree, then proves preservation through the existing Python–Lean command compiler. The generator never runs the submitted source.

## Use it

From the repository root with the Lean toolchain and Python dependencies installed, build the parser and request a validated translation of a single function.

```sh
lake build PyLean.TextParse
printf 'def combine(x: int, y: int) -> int:\n    return (x * 3 + y) // 2\n' >/tmp/combine.py
python -m pythonlean.textcert /tmp/combine.py >/tmp/Combine.lean
lake env lean /tmp/Combine.lean
```

Only accept a successful Lean check. Python may propose a syntax tree for a function outside the grammar. The exact parsing obligation must still reduce to equality in the kernel. The CLI includes the whole supplied file, including the terminal LF. For the five repository fixtures the unit of selection is the exact top-level definition span, from `def` through the final statement, without the following newline. After `make bootstrap`, verify that the committed terms match the selected source files with `python -m pythonlean.textcert --check`.

## The chain of evidence

1. [Generator](../pythonlean/textcert.py). CPython's AST proposes a tree. The exact source text is embedded alongside it. The kernel does not need to trust this proposed tree. File identity and selection of the intended definition remain external. Pinned source hashes and the byte-for-byte regeneration check address these two concerns.
2. [Grammar](../PyLean/TextParse.lean). Lean scans the characters, checks the signature, indentation, docstring limits, variable bindings and operator precedence, consumes all tokens, and computes the parsed term. Every committed `*_parse` theorem establishes successful parsing to a particular definition by reduction. The weaker result that both sides reject a string would not suffice.
3. [Reference and target](../PyLean/Text.lean). The reference evaluator uses an association list and integer operations, with exception propagation and lazy branches. The lowering uses the shared PyLean heap runtime, string-dispatched operators, a return command and the continuation compiler. Structural induction proves expression preservation, including floor division and modulo by a signed divisor and failure on zero. The command correctness theorem handles the final state. The observed result is an integer or an exception class. Wrong arity gives `TypeError`.
4. [Witnesses](../PyLean/TextFixtures.lean) and [application links](../PyLean/TextApplications.lean). The three arithmetic fixtures connect to the existing Leanfran translations. The original development examples p036 and p056 connect to the existing general compiler outputs at depth one, with all integer arguments. This also transfers the triangular-number recurrence and signum range to exact text. The examples were selected for their expressive features on already public development data. They do not provide a held-out coverage estimate.

## Scope

One isolated function, standard unshadowed builtins (including `ValueError`), at least one typed positional parameter, integer return annotation, exact built-in integer inputs and unbounded mathematical arithmetic. Parameter annotations may be `int` or `float` because Python accepts integer calls to the latter. Float arguments, booleans, subclasses, argument defaults, decorators, user-defined arithmetic, import effects and exceptions other than the modeled classes are outside this claim. The source form allows a standalone docstring with triple double quotes on their own indented lines, one optional negative guard returning an expression or raising a literal ValueError, then a return. Arithmetic supports decimal literals of at most 640 digits, names, parentheses, unary minus, addition, subtraction, multiplication, floor division and remainder. A top-level conditional expression uses integer truth. Use ASCII names beginning with a letter, LF line endings and four spaces per indentation level. No hidden free variables, side effects or implicit host callbacks are admitted.

The grammar and the reference rules are explicit formal definitions of a Python subset. Their adequacy with respect to CPython still needs external justification. CPython bytecode execution, file loading, compiler resource limits, the host environment, native code generation, code surrounding the selected definition and the rest of the benchmark remain outside the theorem.

## Validation

Run `python -m pythonlean.textchecks` after building the parser. The [differential harness](../pythonlean/textchecks.py) runs 12 fixed synthetic arithmetic functions over every ordered pair of integers from −4 through 4. It compares the complete function strings as translated by Lean with the same definitions executed by CPython. All [972 calls](../artifacts/text/bounded.json) matched, including 36 zero-divisor exceptions. A [single measured replay](../artifacts/text/resources.json) took 12.396 s and peaked at 693.2 MiB of sampled process-tree RSS. The replay uses prebuilt imports and no inference or manual edits. The shared host was under varying load. These cases test precedence, unary signs, signed remainders, conditional evaluation and error behavior. They are separate from any real-program denominator.

Both interpreters use Lean’s integer division and remainder operations. A separate proof in [TextTests](../PyLean/TextTests.lean) characterizes the exact source functions for `x // y` and `x % y` without using these operations in the specification. For every nonzero divisor the joint result is `(q, r)` if and only if `x = y*q + r` and the remainder satisfies `0 ≤ r < y` for positive divisors or `y < r ≤ 0` for negative divisors.

The [kernel regressions](../PyLean/TextTests.lean) check rejection of unsupported syntax, a malformed signature and a forged parse tree as well as concrete observations including bad arity. [Python tests](../tests/test_textcert.py) check reproducibility and that the generator does not execute submitted code.

## Discover and check an integer polynomial identity

The [second generator](../pythonlean/laws.py) accepts one exact definition with a polynomial return over positional inputs. It handles one to eight parameters. Degree three is the default, with a configurable upper bound of four for discovery. Use it on a new file as follows.

```sh
printf 'def energy(x: int, y: int) -> int:\n    return (x - y) * (x - y)\n' >/tmp/energy.py
python -m pythonlean.laws /tmp/energy.py --degree 2 >/tmp/Energy.lean
lake env lean /tmp/Energy.lean
```

A small arithmetic evaluator supplies observations to multivariate Newton interpolation. The solver uses nonnegative points of total degree at most the requested bound, subtracts lower binomial terms and converts the result to a polynomial in ordinary powers using exact rationals. Nonintegral coefficients and failed challenges stop generation. An independent Lean reduction checks the actual syntax. The proof normalizes the returned expression in the integer ring, derives an executable result via preservation and proves the exact change for an arbitrary simultaneous shift of every argument. Every hypothesis remains provisional until Lean succeeds. Unsupported Python syntax and expensive expressions can fail to check.

The [overfitting control](../tests/test_laws.py) uses a nonzero polynomial with roots at every training and challenge point of the constant fit. Inference proposes zero. At 3 the value is −1,920. The test requires Lean to reject the identity by failing to prove the algebraic goal, and separately checks a valid nontrivial polynomial. This control tests the separation between finite discovery and universal proof.

The [four additional exact definitions](../PyLean/Laws.lean) come from two development files in TheAlgorithms/Python ([MIT license](../benchmark/LICENSE.md)). Two are panel members d0461 and d0611, and two are unscored neighbors. Inference recovers three polynomial functions. The parent routine uses floor division and receives only the parser and compiler proofs automatically. The [separate application proofs](../PyLean/IndexContracts.lean) specify the intended uses.

* In word search, the key for row i and column j is m·n·i + j on a grid of height m and width n. Lean proves equal keys exactly characterize equal positions if m is positive and both columns are in [0,n). Its proof works even for arbitrary integer rows. A concrete collision outside the admissible columns explains the restriction.
* In the priority queue used by Prim’s algorithm, both child indices exceed their nonnegative parent, they are consecutive, and applying the original parent function to either returns the parent. This composition holds for all nonnegative indices in the exact source semantics and for the three compiled functions. The proof makes no claim about the rest of either algorithm.

Run `python -m pythonlean.laws --check` to verify the source selection and regeneration, then `lake build PyLean.IndexContracts` to check the proofs. This is a directed study on known programs, separate from the eight contracts in the [synthesis experiment](synth.md).

## Certifying scalar loops from source text

The [loop grammar and simulation](../PyLean/FoldText.lean) add an exact-source route for an isolated positional integer function. A single accumulator is initialized from a pure expression. A loop over range(1, n + 1) uses one augmented arithmetic assignment. The function returns that accumulator. An optional preceding guard raises ValueError on negative inputs. Index, parameter and accumulator must be pairwise distinct. The parser rejects shadowing of range and unsupported updates. It accepts the existing integer expression language, including division by zero and lazy branches, for initialization and update expressions. It requires spaces around the assignment operators. No external execution limit appears in the theorem.

```sh
lake build PyLean.FoldText
cat >/tmp/reduction.py <<'PY'
def total(n: int) -> int:
    acc = 0
    for i in range(1, n + 1):
        acc += i
    return acc
PY
python -m pythonlean.loopcert /tmp/reduction.py >/tmp/Reduction.lean
lake env lean /tmp/Reduction.lean
```

The kernel re-parses the literal string. The source semantics folds a materialized mathematical range using the independent expression interpreter. The target uses tail recursion and calls the compiled initializer and update. A simulation lemma generalizes over index, length and current accumulator. It transfers a failed update as well as a successful continuation. The proof of termination uses structural recursion on remaining length. This model assumes unbounded integers and sufficient resources in the Python execution environment.

A generic induction rule accepts a candidate value after k iterations, a base case, and an obligation for each step k < n. The [generator](../pythonlean/loopcert.py) recognizes two templates, product and sum of consecutive integers. Other accepted bodies receive preservation only. The [committed examples](../PyLean/FoldExamples.lean) include a source-locked factorial from [TheAlgorithms/Python](https://github.com/TheAlgorithms/Python/blob/9059f70e80e3be3c987b9e7c20d63f5053b0d440/data_structures/binary_tree/number_of_possible_binary_trees.py), and a summation fixture. The factorial of any nonnegative input satisfies the independently specified product recurrence and is positive. Every negative input raises ValueError. The second example has the closed form 2·sum(n) = n·(n+1) on naturals. The application results transfer to the compiled functions through the preservation proofs.

The [regression test](../tests/test_loopcert.py) compares all inputs from −10 through 100 plus 300 and 512 against CPython, checking successful values independently against math.factorial. It changes the loop bound in another source and requires the kernel to reject the old translation. These are directed tests on known cases. Rebuild with `python -m pythonlean.loopcert --check` and `lake build PyLean.FoldExamples`.
