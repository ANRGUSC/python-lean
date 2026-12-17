import PyLean.Whole

/- A post-hoc four-job counterexample to global makespan optimality.
   Every local step is optimal, and every processor is eligible. -/
namespace PyLean.Heft.Whole.Diamond

def work (x : Nat) := if x = 2 then 10 else 2

def graph : Graph where
  tasks := [0, 1, 2, 3]
  nodes := [1, 0]
  allowed _ _ := true
  duration x p := work x / (p + 1)
  parents x := if x = 0 then [] else if x = 3 then [1, 2] else [0]
  delay _ _ p q := if p = q then 0 else 3
  weight x := 3 * (work x + work x / 2)
  comm _ _ := 6
  now := 0

def alternative : Ledger :=
  [⟨3, ⟨1, 7, 8⟩⟩, ⟨1, ⟨1, 6, 7⟩⟩, ⟨2, ⟨1, 1, 6⟩⟩, ⟨0, ⟨1, 0, 1⟩⟩]

def makespan (s : Ledger) := (s.map fun j => j.pick.stop).foldr max 0

theorem input_valid : WellFormed graph := by
  constructor <;> decide +kernel

theorem feasible : Safe graph alternative := by
  constructor
  · decide +kernel
  · simp [alternative, Legal, graph, work]
  · intro p
    by_cases h : 1 = p
    · subst p
      change Ordered 0 [⟨0, 0, 1⟩, ⟨2, 1, 6⟩, ⟨1, 6, 7⟩, ⟨3, 7, 8⟩]
      simp [Ordered]
    · simp [alternative, calendar, h, Ordered]

theorem covers (x : Nat) : x ∈ alternative.map Job.name ↔ x ∈ graph.tasks := by
  simp [alternative, graph, or_comm, or_left_comm, or_assoc]

theorem priority : order graph = [0, 2, 1, 3] := by
  change ([0, 1] ++ [2, 3]).mergeSort
    (fun a b => decide (scores graph graph.tasks b ≤ scores graph graph.tasks a)) = _
  rw [List.mergeSort_append _ _ (by decide) (by decide),
    List.mergeSort_pair, List.mergeSort_pair]
  simp [scores, graph, work]

set_option maxHeartbeats 1000000 in
theorem counterexample :
    Complete graph [] (execute Patched.source graph []) ∧
    Safe graph alternative ∧
    (∀ x, x ∈ alternative.map Job.name ↔ x ∈ graph.tasks) ∧
    makespan alternative = 8 ∧
    makespan (execute Patched.source graph []).ledger = 10 ∧
    makespan (execute Python.decision graph []).ledger = 10 := by
  refine ⟨from_empty graph input_valid, feasible, covers, rfl, ?_, ?_⟩
  · rw [patched_preserves, execute, priority]
    decide +kernel
  · rw [original_preserves, execute, priority]
    decide +kernel

end PyLean.Heft.Whole.Diamond
