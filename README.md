# Python-Lean

Can we prove a mathematical claim about the Python code people actually run? Python-Lean aims to connect existing Python implementations to independently checkable Lean 4 proofs. Our first case study is the HEFT scheduler in [SAGA](https://github.com/ANRGUSC/saga). The framework is intended for Python programs beyond scheduling.

**Status** — Research plan. The verifier and case study are proposed work.

## Two questions, two proofs

Suppose one processor is forbidden and another can run the task. If both Python and Lean raise an exception, the translation may be faithful even though the scheduler failed to assign the task.

1. **Translation fidelity.** Does the generated Lean code preserve the behavior of the original routine under explicit Python semantics? Include results, exceptions, state changes and termination within the stated scope.
2. **Application correctness.** Under what conditions does the routine choose an eligible processor with the earliest feasible finish time? If the claim fails, publish a small replayable example.

A proof about a formal Python model depends on how accurately that model captures CPython. Document that boundary, including imported libraries, aliasing and floating-point arithmetic.

## First experiment

Compare one scheduling decision in [SAGA's HEFT implementation](https://github.com/ANRGUSC/saga/blob/main/src/saga/schedulers/heft.py) across CPython and Lean. Exercise ties, placement restrictions and partial schedules. Use [Stateright Frontends](https://github.com/ANRGUSC/stateright-frontends) to explore bounded inputs and replay the first divergence. Keep bounded agreement, conditional proofs and closed proofs separate.

## Coding agent prompt

Build a reusable framework in [ANRGUSC/python-lean](https://github.com/ANRGUSC/python-lean) for proving mathematical properties of existing Python implementations in Lean 4. Evaluate [PastaLean](https://github.com/siddhartha-gadgil/PastaLean) and [Leanfran](https://github.com/conao3/lean-leanfran) for translation and investigate [PySem](https://arxiv.org/abs/2612.07467) as a reference semantics. Reuse suitable components. For each supported routine, generate a Lean proof that its translation preserves observable behavior under explicit Python semantics. Separately prove the application property and connect the two theorems. Identify unsupported constructs and trusted assumptions explicitly.

Start with processor selection in [SAGA](https://github.com/ANRGUSC/saga)’s HEFT scheduler. Pin the source revision and use [Stateright Frontends](https://github.com/ANRGUSC/stateright-frontends) to compare Python and Lean on small instances, replaying differences in choices, exceptions and schedule updates. Prove or refute the claim that HEFT selects an eligible processor with minimum feasible finish time whenever one exists under stated preconditions. Preserve counterexamples, compare against [Nagini](https://github.com/viperproject/nagini) where feasible, and commit reproducible tests, proofs and CI. Report bounded checks, conditional proofs and closed proofs separately, along with coverage, runtime and peak memory.
