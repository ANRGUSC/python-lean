def update(record, increase):
    alias = record
    alias.balance += increase
    return record.balance


def post(ledger, amount):
    alias = ledger
    alias["balance"] += amount
    if amount < 0:
        raise ValueError("debit")
    return ledger["balance"]


def visit(xs, i):
    alias = xs
    alias.append(i)
    return xs[i]


def floor(a, b):
    return [a // b, a % b]
