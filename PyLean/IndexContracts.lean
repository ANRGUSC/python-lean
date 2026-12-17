import PyLean.Laws

namespace PyLean.Text

/-- Increasing the row changes the key by at least one full column span. -/
private theorem separate (m n i j k l : Int) (hm : 0 < m) (hn : 0 < n)
    (hj : j < n) (hl : 0 ≤ l) (h : i < k) :
    m*n*i+j < m*n*k+l := by
  have scale : n ≤ m*n := by
    simpa using Int.mul_le_mul_of_nonneg_right (show 1 ≤ m by omega) (show 0 ≤ n by omega)
  have step := Int.mul_le_mul_of_nonneg_left (show i+1 ≤ k by omega) (show 0 ≤ m*n by omega)
  rw [Int.mul_add, Int.mul_one] at step
  omega

/-- Key equality is equivalent to position equality on any positive grid.
The contract works for every integer row. Only the columns require bounds. -/
theorem grid_injective (m n i j k l : Int) (hm : 0 < m)
    (hj : 0 ≤ j ∧ j < n) (hl : 0 ≤ l ∧ l < n) :
    semantics d0461Src [m,n,i,j] = semantics d0461Src [m,n,k,l] ↔ i = k ∧ j = l := by
  rw [d0461_law, d0461_law]
  constructor
  · intro h
    have e := Except.ok.inj (Option.some.inj h)
    have r : i = k := by
      by_cases lt : i < k
      · have := separate m n i j k l hm (by omega) hj.2 hl.1 lt
        omega
      by_cases gt : k < i
      · have := separate m n k l i j hm (by omega) hl.2 hj.1 gt
        omega
      omega
    subst k
    exact ⟨rfl, by omega⟩
  · rintro ⟨rfl,rfl⟩
    rfl

/-- The upper bound on the column is essential for a one-row stride. -/
theorem outside_columns :
    semantics d0461Src [1,3,0,3] = semantics d0461Src [1,3,1,0] := by
  rw [d0461_law, d0461_law]
  rfl

theorem parent_value (x : Int) :
    semantics parentIndexSrc [x] = some (.ok ((x-1)/2)) := by
  rw [semantics, parentIndex_parse]
  change some (Except.ok ((x-1).fdiv 2) : Answer) = _
  rw [Int.fdiv_eq_ediv_of_nonneg _ (by decide)]

/-- Compose three exact-text functions. Both child edges are distinct and
return to the same parent. No evaluation fuel occurs in this theorem. -/
theorem heap_edges (i : Int) (hi : 0 ≤ i) :
    ∃ l r : Int, semantics d0611Src [i] = some (.ok l) ∧
      semantics rightChildSrc [i] = some (.ok r) ∧ i < l ∧ r = l+1 ∧
      semantics parentIndexSrc [l] = some (.ok i) ∧
      semantics parentIndexSrc [r] = some (.ok i) := by
  refine ⟨_, _, d0611_law i, rightChild_law i, by omega, by omega, ?_, ?_⟩
  all_goals rw [parent_value]; congr 2 <;> omega

/-- Transfer successful application contracts one call at a time. -/
theorem transfer_ok {src : String} {d : Definition} {args : List Int} {x : Int}
    (parse_ok : parse src = some d) (result : semantics src args = some (.ok x)) :
    executable d args = .ok (.i x) := by
  have h := accepted src d parse_ok args
  rw [result] at h
  exact (Option.some.inj h).symm

/-- The same composition over the actual compiled terms. -/
theorem heap_executable (i : Int) (hi : 0 ≤ i) :
    ∃ l r : Int, executable d0611Def [i] = .ok (.i l) ∧
      executable rightChildDef [i] = .ok (.i r) ∧ i < l ∧ r = l+1 ∧
      executable parentIndexDef [l] = .ok (.i i) ∧
      executable parentIndexDef [r] = .ok (.i i) := by
  obtain ⟨l,r,hl,hr,a,b,p,q⟩ := heap_edges i hi
  exact ⟨l,r,transfer_ok d0611_parse hl, transfer_ok rightChild_parse hr, a,b,
    transfer_ok parentIndex_parse p, transfer_ok parentIndex_parse q⟩

end PyLean.Text
