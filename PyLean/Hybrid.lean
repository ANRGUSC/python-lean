import PyLean.DispatchWhole

namespace PyLean.Heft.Hybrid
open Whole

def span (s : Ledger) := (s.map (fun j => j.pick.stop)).foldr max 0

def outcome (r : Result) : Except (Option Nat) Ledger :=
  if r.failed then .error r.offender else .ok r.ledger

def Good (g : Graph) (s : Ledger) : Prop :=
  Safe g s ∧ ∀ x, x ∈ s.map Job.name ↔ x ∈ g.tasks

/-- A fresh immutable starting snapshot is passed to each child. -/
abbrev Child := Graph → Ledger → Result

def select (g : Graph) (s : Ledger) (fs : List Child) :=
  Scan.reduce span (fun f => outcome (f g s)) fs

theorem preserves (g : Graph) (s : Ledger) (fs : List Child) :
    Scan.loop span (fun f : Child => outcome (f g s)) fs none = select g s fs :=
  Scan.compile _ _ _ (fun _ => rfl) _

theorem optimal (g : Graph) (s : Ledger) (fs : List Child) (ne : fs ≠ [])
    (child : ∀ f ∈ fs, (f g s).failed = false ∧ Good g (f g s).ledger) :
    ∃ f ∈ fs, select g s fs = .ok (some (f g s).ledger) ∧ Good g (f g s).ledger ∧
      ∀ h ∈ fs, span (f g s).ledger ≤ span (h g s).ledger := by
  obtain ⟨f,hf,chosen,best⟩ := Scan.minimum span (fun h : Child => outcome (h g s))
    (fun h => (h g s).ledger) fs ne (fun h hh => by simp [outcome,(child h hh).1])
  exact ⟨f,hf,chosen,(child f hf).2,best⟩

theorem first_failure (g : Graph) (s : Ledger) (pre post : List Child) (f : Child)
    (ok : ∀ h ∈ pre, (h g s).failed = false) (bad : (f g s).failed = true) :
    select g s (pre ++ f :: post) = .error (f g s).offender := by
  unfold select
  induction pre with
  | nil => simp [Scan.reduce,outcome,bad]
  | cons h t ih =>
    have yes := ok h (by simp)
    have e := ih (fun q hq => ok q (by simp [hq]))
    rw [List.cons_append, Scan.reduce, e]
    simp [outcome,yes]

/-- Instantiate with two verified children. The SAGA default test pair uses
CPOP, whose whole-program contract is still open. -/
def heft : Child := fun g s => execute Patched.decideTask g s
def fastest : Child := fun g _ => Dispatch.run Dispatch.reduce .fastest g

theorem pair (g : Graph) (w : WellFormed g) :
    ∃ r, select g [] [heft,fastest] = .ok (some r) ∧ Good g r ∧
      span r ≤ span (heft g []).ledger ∧ span r ≤ span (fastest g []).ledger := by
  have hh := from_empty g w
  rw [patched_preserves] at hh
  have hf := Dispatch.fastest_complete g w
  have valid : ∀ f ∈ [heft,fastest], (f g []).failed = false ∧ Good g (f g []).ledger := by
    intro f h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl
    · exact ⟨hh.success.1,hh.safe,hh.covers⟩
    · exact ⟨hf.success.1,hf.safe,hf.covers⟩
  obtain ⟨f,_,pick,safe,best⟩ := optimal g [] _ (by simp) valid
  exact ⟨_,pick,safe,best heft (by simp),best fastest (by simp)⟩
end PyLean.Heft.Hybrid
