import PyLean.Slots

namespace PyLean.Heft
open Lean (FromJson ToJson)

/-- Task 0 is the current task. Row order is the observed frozenset iteration
order, never a synthetic lexicographic order. -/
structure Input where
  now : Nat
  already : Bool
  rows : List Row
  deriving Repr, FromJson, ToJson

structure Choice where
  node : Nat
  start : Nat
  stop : Nat
  deriving Repr, DecidableEq, FromJson, ToJson

structure Timeline where
  node : Nat
  tasks : List Interval
  deriving Repr, DecidableEq, FromJson, ToJson

structure Observation where
  choice : Option Choice
  exception : Option String
  offender : Option Nat
  schedule : List Timeline
  deriving Repr, DecidableEq, FromJson, ToJson

def snapshot (rows : List Row) : List Timeline := rows.map fun p => ⟨p.node, p.busy⟩

def before (b task : Interval) : Bool :=
  decide (b.start < task.start ∨ (b.start = task.start ∧ b.stop < task.stop))

/-- Abstract specification of bisect_left on a sorted list, then insert. -/
def Python.insert (task : Interval) (bs : List Interval) : List Interval :=
  bs.takeWhile (before · task) ++ task :: bs.dropWhile (before · task)

def insert (task : Interval) : List Interval → List Interval
  | [] => [task]
  | b :: bs => if before b task then b :: insert task bs else task :: b :: bs

theorem insert_preserves (task : Interval) (bs : List Interval) :
    Python.insert task bs = insert task bs := by
  induction bs with
  | nil => rfl
  | cons b bs ih =>
    cases h : before b task <;> simp [Python.insert, insert, h, ← ih]

abbrev Update := Interval → List Interval → List Interval

def commit (write : Update) (c : Choice) (rows : List Row) : List Timeline :=
  rows.map fun p =>
    ⟨p.node, if p.node = c.node then write ⟨0, c.start, c.stop⟩ p.busy else p.busy⟩

abbrev Decision := Except Nat (Option Choice)

/-- Exceptions leave the input schedule unchanged. An empty iterator fails at
next(iter(...)), before there can be any queries. -/
def observe (write : Update) (rows : List Row) : Decision → Observation
  | .error id => ⟨none, some "ConstraintViolation", some id, snapshot rows⟩
  | .ok none => ⟨none, some "StopIteration", none, snapshot rows⟩
  | .ok (some c) => ⟨some c, none, none, commit write c rows⟩

def skip (rows : List Row) : Observation := ⟨none, none, none, snapshot rows⟩

def offer (now : Nat) (p : Row) : Choice :=
  let t := earliest now p
  ⟨p.node, t, t + p.duration⟩

def query (now : Nat) (p : Row) : Except Nat Choice :=
  if p.allowed then .ok (offer now p) else .error p.node

/-- The executable target. Input is the pre-decision snapshot, not a list of
scores or Python-computed start times. -/
def run (i : Input) : Observation :=
  if i.already then skip i.rows
  else observe insert i.rows (Scan.reduce Choice.stop (query i.now) i.rows)

theorem lower_decision (src : Nat → Row → Except Nat Choice)
    (preserves : ∀ now p, src now p = query now p) (i : Input) :
    (if i.already then skip i.rows else
      observe Python.insert i.rows (Scan.loop Choice.stop (src i.now) i.rows none)) = run i := by
  have writes : Python.insert = insert := funext fun b => funext (insert_preserves b)
  rw [run, writes, Scan.compile _ _ _ (preserves i.now)]

end PyLean.Heft
