import PyLean.Generated
import PyLean.Pure

namespace PyLean.Heft

/-- Both the returned assignment and the post-state matter. The quantifier
ranges over *all* feasible starts on *all* processors, not just computed bids. -/
def Optimal (i : Input) (o : Observation) : Prop :=
  ∃ p ∈ i.rows, ∃ t, Feasible i.now p t ∧
    (∀ q ∈ i.rows, ∀ s, Feasible i.now q s → t + p.duration ≤ s + q.duration) ∧
    let c : Choice := ⟨p.node, t, t + p.duration⟩
    o = ⟨some c, none, none, commit insert c i.rows⟩

def Valid (i : Input) : Prop :=
  i.already = false ∧ i.rows ≠ [] ∧ (i.rows.map Row.node).Nodup ∧
  ∀ p ∈ i.rows, Ordered 0 p.busy ∧ 0 < p.duration

def Unrestricted (i : Input) : Prop := ∀ p ∈ i.rows, p.allowed = true

theorem target_optimal (i : Input) (valid : Valid i) (allowed : Unrestricted i) :
    Optimal i (run i) := by
  obtain ⟨fresh, ne, _, ordered⟩ := valid
  have total : ∀ a ∈ i.rows, query i.now a = .ok (offer i.now a) := by
    intro a ha
    simp [query, allowed a ha]
  obtain ⟨p, hp, chosen, low⟩ := Scan.minimum Choice.stop _ _ _ ne total
  refine ⟨p, hp, earliest i.now p, (earliest_correct _ p (allowed p hp) (ordered p hp).1).1,
    ?_, ?_⟩
  · intro q hq s ok
    exact Nat.le_trans (low q hq)
      (Nat.add_le_add_right ((earliest_correct _ q (allowed q hq) (ordered q hq).1).2 s ok) _)
  · simp [run, fresh, chosen, observe, offer]

/-- Transport the application theorem through the generated validation proof. -/
theorem source_optimal (i : Input) (valid : Valid i) (allowed : Unrestricted i) :
    Optimal i (Python.decision i) :=
  decisionCertificate.transfer Optimal i (target_optimal i valid allowed)

/-- A forbidden processor anywhere aborts the scan, even after a finite bid. -/
theorem rejects (now : Nat) (rows : List Row) (blocked : ¬ ∀ p ∈ rows, p.allowed = true) :
    ∃ id, Scan.reduce Choice.stop (query now) rows = .error id := by
  induction rows with
  | nil => simp at blocked
  | cons p ps ih =>
    rw [Scan.reduce]
    cases h : p.allowed with
    | false => exact ⟨p.node, by simp [query, h]⟩
    | true =>
      obtain ⟨id, err⟩ := ih (by simpa [h] using blocked)
      exact ⟨id, by simp [query, h, err]⟩

theorem constraint_failure (i : Input) (fresh : i.already = false)
    (blocked : ¬ Unrestricted i) :
    ∃ id, Python.decision i =
      ⟨none, some "ConstraintViolation", some id, snapshot i.rows⟩ := by
  obtain ⟨id, err⟩ := rejects i.now i.rows blocked
  exact ⟨id, by simp [decision_preserves, run, fresh, err, observe]⟩

theorem exact_boundary (i : Input) (valid : Valid i) :
    Optimal i (Python.decision i) ↔ Unrestricted i := by
  refine ⟨?_, source_optimal i valid⟩
  intro ok
  apply Classical.byContradiction
  intro blocked
  obtain ⟨id, err⟩ := constraint_failure i valid.1 blocked
  obtain ⟨p, _, t, _, _, result⟩ := ok
  rw [err] at result
  simp at result

def witness : Input :=
  ⟨0, false, [⟨0, true, 1, [], []⟩, ⟨1, false, 1, [], []⟩]⟩

def HasFeasible (i : Input) : Prop := ∃ p ∈ i.rows, ∃ t, Feasible i.now p t

theorem counterexample :
    Valid witness ∧ HasFeasible witness ∧ ¬ Optimal witness (Python.decision witness) := by
  have valid : Valid witness := by simp [Valid, witness, Ordered]
  refine ⟨valid, ?_, ?_⟩
  · exact ⟨⟨0, true, 1, [], []⟩, by simp [witness], 0, by simp [Feasible, Free, witness]⟩
  · rw [exact_boundary _ valid]
    simp [Unrestricted, witness]

theorem refutation :
    ¬ ∀ i, Valid i → HasFeasible i → Optimal i (Python.decision i) :=
  fun h => counterexample.2.2 (h witness counterexample.1 counterexample.2.1)

end PyLean.Heft

namespace PyLean.Pure

theorem finish_spec (start duration : Int) :
    finishSource.eval [start, duration] - start = duration := by
  rw [finish_preserves]
  change start + duration - start = _
  omega

theorem slack_spec (deadline start duration : Int) :
    0 ≤ slackSource.eval [deadline, start, duration] ↔ start + duration ≤ deadline := by
  rw [slack_preserves]
  change 0 ≤ deadline - (start + duration) ↔ _
  omega

theorem distance_spec (x y : Int) :
    0 ≤ square_distanceSource.eval [x, y] := by
  rw [square_distance_preserves]
  change 0 ≤ (x - y) * (x - y)
  simpa [Int.pow_succ] using Int.sq_nonneg (x - y)

end PyLean.Pure
