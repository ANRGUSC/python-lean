import PyLean.Correctness

namespace PyLean.Heft

/-- Inserting a positive-duration feasible task cannot trigger add_task's
post-insertion overlap exception in the model. Includes zero-length old jobs. -/
theorem insert_ordered (prev t d : Nat) (bs : List Interval) (pos : 0 < d)
    (ord : Ordered prev bs) (lower : prev ≤ t) (free : Free t d bs) :
    Ordered prev (insert ⟨0, t, t+d⟩ bs) := by
  induction bs generalizing prev with
  | nil => simp [insert, Ordered, lower]
  | cons b bs ih =>
    obtain ⟨h₁, h₂, h₃⟩ := ord
    have hf := free b (by simp)
    rw [insert]
    split
    · rename_i hb
      simp [before] at hb
      exact ⟨h₁, h₂, ih _ h₃ (by omega) (fun c hc => free c (by simp [hc]))⟩
    · rename_i hb
      simp [before] at hb
      exact ⟨lower, Nat.le_add_right _ _, by
        exact ⟨by change t + d ≤ b.start; omega, h₂, h₃⟩⟩

private theorem unique_node {xs : List Row} {p q : Row}
    (distinct : (xs.map Row.node).Nodup) (hp : p ∈ xs) (hq : q ∈ xs)
    (same : p.node = q.node) : p = q := by
  induction xs with
  | nil => simp at hp
  | cons a xs ih =>
    simp only [List.map_cons, List.nodup_cons] at distinct
    rcases List.mem_cons.mp hp with rfl | hpTail <;> rcases List.mem_cons.mp hq with rfl | hqTail
    · rfl
    · exact False.elim (distinct.1 (List.mem_map.mpr ⟨q, hqTail, same.symm⟩))
    · exact False.elim (distinct.1 (List.mem_map.mpr ⟨p, hpTail, same⟩))
    · exact ih distinct.2 hpTail hqTail

theorem poststate_ordered (i : Input) (valid : Valid i) :
    ∀ line ∈ (Python.decision i).schedule, Ordered 0 line.tasks := by
  rcases valid with ⟨fresh, ne, distinct, ord⟩
  by_cases allowed : Unrestricted i
  · obtain ⟨p, hp, t, feat, _, eq⟩ :=
      source_optimal i ⟨fresh, ne, distinct, ord⟩ allowed
    rw [eq]
    intro line hl
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hl
    simp only
    split
    · rename_i same
      have : q = p := unique_node distinct hq hp same
      subst q
      exact insert_ordered 0 t _ _ (ord p hp).2 (ord p hp).1 (Nat.zero_le _) feat.2.2.2
    · exact (ord q hq).1
  · obtain ⟨id, eq⟩ := constraint_failure i fresh allowed
    rw [eq]
    intro line hl
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hl
    exact (ord q hq).1

/-- If the first processor is tied for the minimum, later equal offers cannot
replace it, regardless of the number of processors. -/
theorem first_wins (now : Nat) (p : Row) (ps : List Row)
    (allowed : ∀ q ∈ p :: ps, q.allowed = true)
    (low : ∀ q ∈ ps, (offer now p).stop ≤ (offer now q).stop) :
    (Python.decision ⟨now, false, p :: ps⟩).choice = some (offer now p) := by
  rw [decision_preserves]
  have head : query now p = .ok (offer now p) := by simp [query, allowed p (by simp)]
  by_cases empty : ps = []
  · subst ps
    simp [run, Scan.reduce, Scan.earlier, head, observe]
  have total : ∀ q ∈ ps, query now q = .ok (offer now q) := by
    intro q hq
    simp [query, allowed q (by simp [hq])]
  obtain ⟨q,hq,eq,_⟩ := Scan.minimum Choice.stop _ _ _ empty total
  simp [run, Scan.reduce, head, eq, Scan.earlier, low q hq, observe]

end PyLean.Heft
