import PyLean.Generated

namespace PyLean.Heft.Selector
open Lean (FromJson ToJson)

structure Request where
  task : Input
  oct : List Nat
  etf : Bool
  deriving FromJson

structure Bid where
  pick : Choice
  rank : Nat
  deriving ToJson

def price (r : Request) (t : Nat) (p : Row) : Bid :=
  if r.etf then ⟨⟨p.node, t, t⟩, t⟩ else
    let s := max t r.task.now
    ⟨⟨p.node, s, s+p.duration⟩, r.oct[p.node]?.getD 0 + (s+p.duration)⟩

def readBid (r : Request) (p : Row) : Bid :=
  price r (if r.etf then Python.release r.task.now p.parents
           else Python.start (Python.release 0 p.parents) p.duration p.busy) p

def bid (r : Request) (p : Row) : Bid :=
  price r (if r.etf then ready r.task.now p.parents else earliest 0 p) p

abbrev queryOf (f : Row → Bid) (p : Row) : Except Nat Bid := .ok (f p)
def source (r : Request) := Scan.loop Bid.rank (queryOf (readBid r)) r.task.rows none
def target (r : Request) := Scan.reduce Bid.rank (queryOf (bid r)) r.task.rows

theorem preserves (r : Request) : source r = target r := by
  apply Scan.compile
  intro x
  simp [queryOf, readBid, bid, release_eq, start_eq, earliest]

theorem minimum (r : Request) (h : r.task.rows ≠ []) :
    ∃ p ∈ r.task.rows, source r = .ok (some (bid r p)) ∧
      ∀ q ∈ r.task.rows, (bid r p).rank ≤ (bid r q).rank := by
  rw [preserves]
  exact Scan.minimum Bid.rank _ _ _ h (fun _ _ => rfl)

def choose (r : Request) : Option Bid :=
  match target r with
  | .ok b => b
  | .error _ => none

end PyLean.Heft.Selector
