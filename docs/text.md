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
