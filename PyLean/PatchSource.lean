-- Generated from SAGA PR #75 at e48e9aef4064147afcd5777f4fd99821eca8a434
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
