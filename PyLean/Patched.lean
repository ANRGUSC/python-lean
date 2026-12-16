import PyLean.Update
import PyLean.PatchSource

namespace PyLean.Heft.Patched

def decideTask (i : Input) : Observation :=
  if i.already then skip i.rows else
    match i.rows.filter Row.allowed with
    | [] => unavailable i.rows
    | p :: ps => observe insert i.rows (Scan.reduce Choice.stop (query i.now) (p :: ps))

theorem equivalent (i : Input) : source i = decideTask i := by
  have h : Python.insert = insert := funext fun b => funext (insert_preserves b)
  unfold source decideTask
  rw [h]
  cases i.rows.filter Row.allowed <;> simp [Scan.compile _ _ _ (bid_eq i.now)]

def cert : Certificate Input Observation := ⟨source, decideTask, equivalent⟩

theorem target_minimum (i : Input) (valid : Valid i) (existsSlot : HasFeasible i) :
    Optimal i (decideTask i) := by
  obtain ⟨fresh, _, _, ordered⟩ := valid
  obtain ⟨r, hr, s, hs⟩ := existsSlot
  have mem : r ∈ i.rows.filter Row.allowed := List.mem_filter.mpr ⟨hr, hs.1⟩
  have ne : i.rows.filter Row.allowed ≠ [] := List.ne_nil_of_mem mem
  have total : ∀ a ∈ i.rows.filter Row.allowed, query i.now a = .ok (offer i.now a) := by
    intro a ha
    simp [query, (List.mem_filter.mp ha).2]
  obtain ⟨p, hp, chosen, low⟩ := Scan.minimum Choice.stop _ _ _ ne total
  obtain ⟨inRows, ok⟩ := List.mem_filter.mp hp
  refine ⟨p, inRows, earliest i.now p, (earliest_correct _ p ok (ordered p inRows).1).1, ?_, ?_⟩
  · intro q hq t feasible
    exact Nat.le_trans (low q (List.mem_filter.mpr ⟨hq,feasible.1⟩))
      (Nat.add_le_add_right ((earliest_correct _ q feasible.1 (ordered q hq).1).2 t feasible) _)
  · cases eq : i.rows.filter Row.allowed with
    | nil => contradiction
    | cons x xs =>
      rw [eq] at chosen
      simp [decideTask, fresh, eq, chosen, observe, offer]

theorem source_minimum (i : Input) (valid : Valid i) (h : HasFeasible i) :
    Optimal i (source i) := cert.transfer Optimal i (target_minimum i valid h)

theorem no_candidate (i : Input) (fresh : i.already = false)
    (noneAllowed : ∀ p ∈ i.rows, p.allowed = false) :
    source i = ⟨none, some "ConstraintViolation", none, snapshot i.rows⟩ := by
  have h : i.rows.filter Row.allowed = [] := by
    apply List.filter_eq_nil_iff.mpr
    intro p hp
    simp [noneAllowed p hp]
  simp [source, fresh, h, unavailable]

theorem regression_fixed : Optimal witness (source witness) :=
  source_minimum witness counterexample.1 counterexample.2.1

end PyLean.Heft.Patched
