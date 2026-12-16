import PyLean.Core
import Lean.Data.Json

namespace PyLean.Heft

open Lean (FromJson ToJson)

structure Interval where
  task : Nat
  start : Nat
  stop : Nat
  deriving Repr, DecidableEq, FromJson, ToJson

structure Transfer where
  parentEnd : Nat
  delay : Nat
  deriving Repr, FromJson, ToJson

structure Row where
  node : Nat
  allowed : Bool
  duration : Nat
  parents : List Transfer
  busy : List Interval
  deriving Repr, FromJson, ToJson

/-- Order and nonoverlap of the supplied partial schedule. -/
def Ordered : Nat → List Interval → Prop
  | _, [] => True
  | prev, b :: bs => prev ≤ b.start ∧ b.start ≤ b.stop ∧ Ordered b.stop bs

def Free (t d : Nat) (bs : List Interval) : Prop :=
  ∀ b ∈ bs, t + d ≤ b.start ∨ b.stop ≤ t

/-- Declarative constraints, independent of the gap-search implementation. -/
def Feasible (now : Nat) (p : Row) (t : Nat) : Prop :=
  p.allowed = true ∧ now ≤ t ∧
  (∀ a ∈ p.parents, a.parentEnd + a.delay ≤ t) ∧ Free t p.duration p.busy

end PyLean.Heft
