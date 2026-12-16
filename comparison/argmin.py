"""Normal-return comparison kernel for Nagini. Scores are already evaluated."""

from typing import List
from nagini_contracts.contracts import (
    Acc,
    Implies,
    Ensures,
    Forall,
    Invariant,
    Requires,
    Result,
    list_pred,
)


def argmin(scores: List[int]) -> int:
    Requires(Acc(list_pred(scores)))
    Requires(len(scores) > 0)
    Ensures(Acc(list_pred(scores)))
    Ensures(0 <= Result() < len(scores))
    Ensures(
        Forall(
            int,
            lambda j: (Implies(0 <= j < len(scores), scores[Result()] <= scores[j]), [[scores[j]]]),
        )
    )
    Ensures(
        Forall(
            int, lambda j: (Implies(0 <= j < Result(), scores[Result()] < scores[j]), [[scores[j]]])
        )
    )
    best = 0
    i = 1
    while i < len(scores):
        Invariant(Acc(list_pred(scores)))
        Invariant(0 <= best < i <= len(scores))
        Invariant(
            Forall(int, lambda j: (Implies(0 <= j < i, scores[best] <= scores[j]), [[scores[j]]]))
        )
        Invariant(
            Forall(int, lambda j: (Implies(0 <= j < best, scores[best] < scores[j]), [[scores[j]]]))
        )
        if scores[i] < scores[best]:
            best = i
        i += 1
    return best
