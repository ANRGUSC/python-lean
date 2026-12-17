import PyLean.Extended

namespace PyLean.Py

/-- The output is within half an integer of the exact ratio, and even on a tie.
    This formulation requires neither real numbers nor a floating point oracle. -/
def NearestEven (n : Int) (d : Nat) (z : Int) : Prop :=
  2 * (n - z*d).natAbs ≤ d ∧ (2 * (n - z*d).natAbs = d → z % 2 = 0)

private theorem mag (a d : Nat) (hd : 0 < d) :
    NearestEven a d (if bump (a/d) (a%d) d then (↑(a/d) : Int) + 1 else ↑(a/d)) := by
  have h := nearest (a/d) (a%d) d (Nat.mod_lt _ hd)
  have hm := Nat.mod_add_div a d
  rw [Nat.mul_comm d] at hm
  have hr := Nat.mod_lt a hd
  unfold NearestEven
  by_cases hb : bump (a/d) (a%d) d = true
  · simp only [hb, ite_true] at h ⊢
    rw [Int.add_mul, Int.one_mul]
    omega
  · simp only [hb, Bool.false_eq_true, ite_false] at h ⊢
    omega

/-- The finite-value interface isolates decoding of IEEE bits from rounding. -/
theorem integer_round_correct (x : Float) (n : Int) (d : Nat)
    (decode : dyadic x = .ok (n,d)) (positive : 0 < d) :
    ∃ z, integerRound "round" x = .ok (.i z) ∧ NearestEven n d z := by
  let m : Int := if bump (n.natAbs / d) (n.natAbs % d) d then ↑(n.natAbs / d) + 1 else ↑(n.natAbs / d)
  have best : NearestEven n.natAbs d m := mag _ _ positive
  refine ⟨if n < 0 then -m else m, ?_, ?_⟩
  · unfold integerRound
    rw [decode]
    rfl
  · unfold NearestEven at best ⊢
    split
    · rw [Int.neg_mul]
      omega
    · omega

theorem round_nan (x : Float) (bad : x.isNaN = true) :
    integerRound "round" x = .error "ValueError" := by
  unfold integerRound dyadic
  rw [ite_eq_left bad]
  rfl

theorem round_infinity (x : Float) (ok : x.isNaN = false) (bad : x.isInf = true) :
    integerRound "round" x = .error "OverflowError" := by
  unfold integerRound dyadic
  simp only [ok, Bool.false_eq_true, ite_false, bad, ite_true]
  rfl

end PyLean.Py
