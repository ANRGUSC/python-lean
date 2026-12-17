"""Synthesize polynomial contracts, replay their counterexamples and certify the survivors."""

import argparse
import ast
from itertools import combinations, product
import json
from math import prod
import re
import subprocess

from . import ROOT
from .compiler import Compiler, HEADER, ls, q
from .corpus import corpus, original
from scout.engine import run
from scout.miner import propose


def basis(n, degree):
    return [inds for d in range(degree + 1) for inds in combinations(range(n), d)]


def features(xs, terms):
    return [prod(xs[i] for i in inds) for inds in terms]


def solve(samples, terms):
    """Find the simplest exact fit. Lexicographic objectives remove model tie dependence."""
    cs = [f"c{i}" for i in range(len(terms))]
    query = [f"(declare-const {c} Int)" for c in cs]
    query.extend(f"(assert (and (<= -8 {c}) (<= {c} 8)))" for c in cs)
    for xs, y in samples:
        dot = " ".join(f"(* {c} {v})" for c, v in zip(cs, features(xs, terms), strict=True))
        query.append(f"(assert (= (+ {dot}) {y}))")
    for c in reversed(cs):
        query.append(f"(minimize (ite (< {c} 0) (- {c}) {c}))")
        query.append(f"(minimize {c})")
    query += ["(check-sat)", "(get-value (" + " ".join(cs) + "))"]
    proc = subprocess.run(
        ["z3", "-in"], input="\n".join(query) + "\n", text=True, capture_output=True, timeout=60
    )
    if proc.stdout.startswith("unsat\n"):
        return None
    proc.check_returncode()
    output = re.sub(r"\(- (\d+)\)", r"-\1", proc.stdout)
    table = dict(re.findall(r"\((c\d+) (-?\d+)\)", output))
    if not output.startswith("sat\n") or len(table) != len(cs):
        raise ValueError(output)
    return [int(table[c]) for c in cs]


def conjecture(names, terms, coeff):
    summands = []
    for ids, c in zip(terms, coeff, strict=True):
        if c:
            factors = [names[i] for i in ids]
            if not factors or c != 1:
                factors.insert(0, f"({c})")
            summands.append(" * ".join(factors))
    return " + ".join(summands) or "0"


def replay(truth):
    """Property Scout proposes the candidate's global check. Terminal rows are full probe IDs."""
    g = dict(
        format="scout/1",
        mode="Terminal",
        initial=list(range(len(truth))),
        atoms={"matches": "state"},
        rows=[dict(actions=[], truth=["matches"] if ok else []) for ok in truth],
    )
    candidates, _, _ = propose(g, dict(roles={"matches": "contract"}, windows=[]))
    (check,) = [c for c in candidates if c.family == "universality" and c.scope == "global"]
    formula, _, _ = check.compile(g["atoms"])
    job = formula, ()
    verdict = run(g, [job])[job]
    if verdict["verdict"] == "Verified" and all(truth):
        return None
    if verdict["verdict"] == "Violated":
        index = verdict["trace"]["start"]
        if not truth[index]:
            return index
    raise RuntimeError(verdict)


def fit(names, examples, max_degree=2):
    """Counterexample-guided fit. Z3 sees only the seed and returned counterexamples."""
    samples = [examples[0]]
    history = []
    for degree in range(max_degree + 1):
        terms = basis(len(names), degree)
        while True:
            coeff = solve(samples, terms)
            if coeff is None:
                history.append(dict(degree=degree, status="inconsistent"))
                break
            expr = conjecture(names, terms, coeff)
            predicted = [
                sum(c * v for c, v in zip(coeff, features(xs, terms), strict=True))
                for xs, _ in examples
            ]
            wrong = replay(
                [expected == y for (_, expected), y in zip(examples, predicted, strict=True)]
            )
            if wrong is None:
                return dict(expression=expr, degree=degree, probes=len(examples), history=history)
            xs, y = examples[wrong]
            if (xs, y) in samples:
                raise RuntimeError("model violated an observed equation")
            samples.append((xs, y))
            history.append(
                dict(
                    degree=degree,
                    expression=expr,
                    inputs=xs,
                    actual=y,
                    predicted=predicted[wrong],
                    status="counterexample",
                )
            )
    return dict(expression=None, degree=None, probes=len(examples), history=history)


# Development subjects with independently specified domains and mathematical targets.
# The generator uses the target only in the validation theorem, never to train the fit.
GATES = {
    "p032": "x && !y",
    "p046": "x != y",
    "p049": "!(x || y)",
    "p058": "x || y",
    "p068": "!(x && y)",
}
# (index variable, first index, parameter probe domains, intended base and increment)
SERIES = {
    "p036": ("position", 0, {}, "0", "k+1"),
    "p082": ("num", 0, {"sides": range(3, 8)}, "0", "(sides-2)*k+1"),
    "p090": ("n", 1, {"a": range(-2, 3), "d": range(-2, 3)}, "a", "a+(k+1)*d"),
}

PRELUDE = """
namespace PyLean.Synth

def bit (x : Bool) : Int := if x then 1 else 0

def series (base : Int) (delta : Int → Int) : Nat → Int
  | 0 => base
  | k+1 => series base delta k + delta k

theorem guarded (s : S) (guard body : E) (n : Int)
    (ha : active s = true) (hp : readE guard s = .ok (.b false))
    (h : body (store s "$cond" (.b false)) = .ok (.i n)) :
    result (eval (seq [branch guard (seq [fail "ValueError"]) (seq []), ret body]) s) = .ok (.i n) := by
  have e : eval (branch guard (seq [fail "ValueError"]) (seq [])) s =
      store s "$cond" (.b false) := by
    simp only [branch, eval, ha, ↓reduceIte, step, hp]
    simp [active] at ha
    simp [seq, eval, store, active, ha]
    rfl
  have hs : active (store s "$cond" (.b false)) = true := ha
  change result (eval (ret body) (eval (branch guard (seq [fail "ValueError"]) (seq [])) s)) = _
  rw [e]
  simp only [ret, step, eval, hs, ↓reduceIte, h]
  rfl

theorem floor_step (x y d : Int) (h : y = x + 2*d) :
    y.fdiv 2 = x.fdiv 2 + d := by
  simp [Int.fdiv_eq_ediv_of_nonneg]
  omega

"""


def gate(key, fn):
    samples = [(pair, fn(*pair)) for pair in product(range(2), repeat=2)]
    fit_result = fit(["(bit x)", "(bit y)"], samples)
    poly = fit_result["expression"]
    if poly is None:
        raise ValueError(key)
    code = f"""
theorem {key}_polynomial (x y : Bool) :
    result (source {key} 1 [.i (bit x), .i (bit y)]) = .ok (.i ({poly})) := by
  cases x <;> cases y <;> rfl

theorem {key}_spec (x y : Bool) :
    result (target {key} 1 [.i (bit x), .i (bit y)]) = .ok (.i (bit ({GATES[key]}))) := by
  rw [← {key}_preserves, {key}_polynomial]
  cases x <;> cases y <;> rfl
"""
    return code, dict(polynomial=fit_result)


def num_expr(node):
    match node:
        case ast.Name(id=name):
            return name
        case ast.Constant(value=int() as n):
            return str(n)
        case ast.BinOp(op=op, left=x, right=y):
            sym = {ast.Add: "+", ast.Sub: "-", ast.Mult: "*", ast.Pow: "^"}[type(op)]
            return f"({num_expr(x)} {sym} {num_expr(y)})"
    raise ValueError(node)


def guard_proof(node, init, c):
    def unit(n):
        e = c.expr(n)
        name = n.left.id
        op = {ast.Lt: "<", ast.LtE: "≤"}[type(n.ops[0])]
        y = n.comparators[0].value
        test = f"({name} {op} {y})"
        return e, test

    if isinstance(node, ast.BoolOp) and isinstance(node.op, ast.Or):
        x, y = node.values
        a, p = unit(x)
        b, t = unit(y)
        return f"""    have hp : readE {a} ({init}) = .ok (.b (decide {p})) := rfl
    have hq : readE {b} ({init}) = .ok (.b (decide {t})) := rfl
    simp only [decide_eq_false (show ¬{p} by omega)] at hp
    simp only [decide_eq_false (show ¬{t} by omega)] at hq
    change (Py.cond {a} {a} {b} ({init})).map (resolve ({init})) = _
    unfold Py.cond
    rw [hp]
    exact hq"""
    a, p = unit(node)
    return f"""    change Except.ok (V.b (decide {p})) = _
    rw [decide_eq_false (show ¬{p} by omega)]"""


def recurrence(key, fn, c):
    index, offset, params, intended_base, intended_delta = SERIES[key]
    initial = []
    deltas = []
    for values in product(*params.values()):

        def f(n, values=values):
            arg = {**dict(zip(params, values, strict=True)), index: n + offset}
            return fn(*(arg[name] for name in c.params))

        initial.append((values, f(0)))
        deltas.extend(((k, *values), f(k + 1) - f(k)) for k in range(7))
    info = dict(base=fit(list(params), initial), increment=fit(["k", *params], deltas))
    base = info["base"]["expression"]
    delta = info["increment"]["expression"]
    if base is None or delta is None:
        raise ValueError(key)
    guard, body = c.f.body[1:]
    if not isinstance(body.value.op, ast.FloorDiv) or body.value.right.value != 2:
        raise ValueError("proof template requires floor division by two")
    poly = num_expr(body.value.left)
    x = " ".join(params)
    binder = f"({x} : Int)" if x else ""
    allx = " ".join(c.params)
    cond = {"p036": "position ≥ 0", "p082": "num ≥ 0", "p090": "n > 0"}[key]
    extra = " (sides_ok : sides ≥ 3)" if key == "p082" else ""
    proof = " sides_ok" if extra else ""
    args = ls(".i " + a for a in c.params)
    init = f"enter {ls(q(a) for a in c.params)} {args}"

    var = " ".join(f"(↑m+{offset})" if a == index else a for a in c.params)
    nargs = ls(".i " + (f"(↑m+{offset})" if a == index else a) for a in c.params)
    code = f"""
private def {key}_top ({allx} : Int) : Int := {poly}

private theorem {key}_read ({allx} : Int) (ok : {cond}){extra} :
    result (source {key} 1 {args}) = .ok (.i (({key}_top {allx}).fdiv 2)) := by
  have hg : readE {c.expr(guard.test)} ({init}) = .ok (.b false) := by
{guard_proof(guard.test, init, c)}
  exact guarded ({init}) {c.expr(guard.test)} {c.expr(body.value)}
      (({key}_top {allx}).fdiv 2) rfl hg rfl

private theorem {key}_invariant {binder} (m : Nat) :
    ({key}_top {var}).fdiv 2 = series ({base}) (fun k => {delta}) m := by
  induction m with
  | zero =>
    simp [series, {key}_top, Int.fdiv_eq_ediv_of_nonneg]
  | succ m ih =>
    rw [series, ← ih]
    apply floor_step
    simp only [{key}_top, Int.natCast_succ]
    grind

theorem {key}_spec {binder} (m : Nat){extra} :
    result (target {key} 1 {nargs}) =
      .ok (.i (series ({intended_base}) (fun k => {intended_delta}) m)) := by
  have base_ok : ({base} : Int) = {intended_base} := by grind
  have step_ok : (fun k : Int => {delta}) = (fun k => {intended_delta}) := by
    funext k
    grind
  rw [← {key}_preserves, {key}_read {var} (by omega){proof}, {key}_invariant, base_ok, step_ok]
"""
    return code, info


def generate():
    chunks = [HEADER, PRELUDE]
    evidence = {}
    for r, path, m, f in corpus("dev"):
        key = r["id"]
        if key not in GATES and key not in SERIES and key != "p015":
            continue
        fn = original(path, m, f)
        c = Compiler(m, f)
        code = c.generate(key)
        chunks.append(
            "\n".join(line for line in code.splitlines() if not line.startswith("#print"))
        )
        if key == "p015":
            continue
        if key in GATES:
            proof, info = gate(key, fn)
        else:
            proof, info = recurrence(key, fn, c)
        chunks.append(proof)
        evidence[key] = dict(source=r["file"], name=r["name"], fits=info)
        print("Generated", key, flush=True)
    if set(evidence) != (GATES.keys() | SERIES.keys()):
        raise ValueError("missing fixed development subject")
    chunks.append("end PyLean.Synth\n")
    return "\n".join(chunks), evidence


def summary(evidence):
    """Prefix ablations use identical samples. Each stronger search extends the same prefix."""

    def stages(row):
        return list(row["fits"].values())

    rows = list(evidence.values())
    return {
        "subjects": len(rows),
        "without_counterexample_feedback": sum(
            all(not f["history"] for f in stages(row)) for row in rows
        ),
        "affine_only": sum(
            all(f["degree"] is not None and f["degree"] <= 1 for f in stages(row)) for row in rows
        ),
        "with_interactions": sum(all(f["degree"] is not None for f in stages(row)) for row in rows),
        "counterexamples": sum(
            item["status"] == "counterexample"
            for row in rows
            for f in stages(row)
            for item in f["history"]
        ),
    }


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument(
        "--check", action="store_true", help="check against the committed artifacts"
    )
    args = parser.parse_args()
    generated, evidence = generate()
    metrics = summary(evidence)
    report = json.dumps(dict(search=metrics, subjects=evidence), indent=2, sort_keys=True) + "\n"
    files = {ROOT / "PyLean/Synth.lean": generated, ROOT / "artifacts/synth/search.json": report}
    for file, contents in files.items():
        if args.check and file.read_text() != contents:
            raise SystemExit(f"Mismatch in {file}")
    if not args.check:
        for file, contents in files.items():
            file.parent.mkdir(exist_ok=True, parents=True)
            file.write_text(contents)
    print(json.dumps(metrics, sort_keys=True))
    print("Search only. Check the generated theorems with lake build PyLean.SynthPower.")


if __name__ == "__main__":
    main()
