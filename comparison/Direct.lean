import Std

/- Independent hand transcription by a language model of p036, p052 and p056.
   Typed arguments only. Signum is specialized to integers. -/
namespace Direct

def triangular (n : Int) : Except String Int :=
  if n < 0 then .error "ValueError" else .ok (n * (n+1) / 2)

theorem triangular_step (n : Nat) :
    triangular (n+1 : Nat) = .ok ((n : Int)*(n+1)/2 + n+1) := by
  simp [triangular, Int.add_mul, Int.mul_add]
  rw [ite_eq_right (by omega)]
  congr 1
  omega

def even (n : Int) := decide (n % 2 = 0)
theorem even_period (n : Int) : even (n+2) = even n := by
  unfold even
  simp

def signum (n : Int) : Int := if n < 0 then -1 else if n ≠ 0 then 1 else 0
theorem signum_range (n : Int) : -1 ≤ signum n ∧ signum n ≤ 1 := by
  unfold signum
  split <;> first | omega | (split <;> omega)

#print axioms triangular_step
#print axioms even_period
#print axioms signum_range
end Direct
