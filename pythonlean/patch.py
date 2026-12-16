"""Project PR #75 to the same exact-tick vocabulary as the original."""

import ast
from hashlib import sha256

from . import DEPS
from .pure import require
from .sources import LOCK


def fetch(name):
    path = DEPS / "saga75" / name
    require(sha256(path.read_bytes()).hexdigest() == LOCK["pr75"]["sha256"][name], name)
    return path.read_text()


def patched(ir):
    lib = fetch("saga/__init__.py")
    heft = fetch("saga/schedulers/heft.py")
    method = ir(heft)[-1]["methods"][0]
    body = method["body"][-2]["body"]
    scan = body[7]
    require(
        body[2]["value"]["orelse"]["node_type"] == "ListComp"
        and scan["iter"]["id"] == "candidates"
        and scan["body"][2]["test"]["op"] == "lt"
        and body[10]["value"]["keywords"]["start"]["id"] == "best_start_time",
        "expected filtered strict minimum with preserved start",
    )
    require(
        "node.name in allowed" in heft
        and "best = (node, start_time)" in heft
        and "math.nextafter(start, math.inf)" in lib,
        "unrecognized transfer",
    )

    # Compare generated gap guards after proving that the nextafter guard is
    # unreachable over exact nonnegative integer ticks.
    def normalize(source):
        class Exact(ast.NodeTransformer):
            def visit_Call(self, node):
                if isinstance(node.func, ast.Name) and node.func.id == "_finish_time":
                    return ast.BinOp(node.args[0], ast.Add(), node.args[1])
                return self.generic_visit(node)

        return ast.unparse(Exact().visit(ast.parse(source)))

    from .sources import SAGA

    old = (SAGA / "saga/__init__.py").read_text()

    def method_body(text):
        return next(
            n
            for n in ast.walk(ast.parse(text))
            if isinstance(n, ast.FunctionDef) and n.name == "get_earliest_start_time"
        )

    require(
        normalize(ast.unparse(method_body(lib))) == normalize(ast.unparse(method_body(old))),
        "gap search changed",
    )
    return f"""-- Generated from SAGA PR #75 at {LOCK["pr75"]["revision"]}
import PyLean.Generated

namespace PyLean.Heft.Patched

theorem exact_progress (start duration : Nat) (positive : 0 < duration) :
    ¬ start + duration ≤ start := by omega

def bid (now : Nat) (p : Row) : Except Nat Choice :=
  if p.allowed then
    let t := Python.start (Python.release now p.parents) p.duration p.busy
    .ok ⟨p.node, t, t + p.duration⟩
  else .error p.node

theorem bid_eq (now : Nat) (p : Row) : bid now p = query now p := by
  simp [bid, query, offer, start_preserves]

def unavailable (rows : List Row) : Observation :=
  ⟨none, some "ConstraintViolation", none, snapshot rows⟩

def source (i : Input) : Observation :=
  if i.already then skip i.rows else
    match i.rows.filter Row.allowed with
    | [] => unavailable i.rows
    | p :: ps =>
      observe Python.insert i.rows (Scan.loop Choice.stop (bid i.now) (p :: ps) none)

end PyLean.Heft.Patched
"""
