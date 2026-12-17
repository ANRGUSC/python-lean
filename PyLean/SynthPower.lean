import PyLean.Synth

open PyLean.Machine PyLean.Py
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

namespace PyLean.Synth

private def zeroCheck : E := op "Eq" (varE "b") (lit (.i 0))
private def initAB (a n : Int) := enter ["a", "b"] [.i a,.i n]
private def checkAB := branch zeroCheck (seq [ret (lit (.i 1))]) (seq [])
private def checkedAB (a n : Int) := store (initAB a n) "$cond" (.b false)
private def recurHalf (f : List V → S) : E :=
  invoke f [varE "a", op "FloorDiv" (varE "b") (lit (.i 2))]
private def evenTest : E := op "Eq" (op "Mod" (varE "b") (lit (.i 2))) (lit (.i 0))
private def finishAB : C := branch evenTest
  (seq [ret (op "Mult" (varE "half") (varE "half"))])
  (seq [ret (op "Mult" (op "Mult" (varE "a") (varE "half")) (varE "half"))])
private def storedAB (a n v : Int) := store (checkedAB a n) "half" (.i v)

private theorem skip_zero (a n : Int) (nz : n ≠ 0) :
    eval checkAB (initAB a n) = checkedAB a n := by
  have h : readE zeroCheck (initAB a n) = .ok (.b (n == 0)) := rfl
  have act : active (initAB a n) = true := rfl
  have b : (n == 0) = false := by simp [nz]
  simp only [checkAB, branch, eval, act, ↓reduceIte, step, h, b]
  rfl

private theorem half_step (a n v : Int) (d : Nat) (nz : n ≠ 0)
    (h : result (source p015 d [.i a, .i (n.fdiv 2)]) = .ok (.i v)) :
    result (source p015 (d+1) [.i a, .i n]) =
      .ok (.i (if n.fmod 2 == 0 then v*v else a*v*v)) := by
  let f := source p015 d
  change result (eval finishAB (eval (assign ["half"] [recurHalf f])
      (eval checkAB (initAB a n)))) = _
  rw [skip_zero a n nz]
  have c : recurHalf f (checkedAB a n) = .ok (.i v) := h
  have e : eval (assign ["half"] [recurHalf f]) (checkedAB a n) = storedAB a n v := by
    have act : active (checkedAB a n) = true := rfl
    simp only [assign, step, eval, act, ↓reduceIte]
    change (match (recurHalf f (checkedAB a n)).map (fun y => [y]) with
       | .error msg => stop (checkedAB a n) msg
       | .ok vs => (["half"].zip vs).foldl (fun t (k,w) => bindVar t k w) (checkedAB a n)) = _
    rw [c]
    rfl
  rw [e]
  have mod : readE evenTest (storedAB a n v) = .ok (.b (n.fmod 2 == 0)) := rfl
  have act : active (storedAB a n v) = true := rfl
  simp only [finishAB, branch, eval, act, ↓reduceIte, step, mod]
  cases (n.fmod 2 == 0) <;> rfl

/-- Depth d+1 suffices for all exponents strictly below 2^d. -/
theorem half_power (a : Int) (n d : Nat) (fits : n < 2^d) :
    result (source p015 (d+1) [.i a,.i n]) = .ok (.i (a^n)) := by
  induction d generalizing n with
  | zero =>
    rw [Nat.pow_zero] at fits
    have hn : n = 0 := by omega
    subst n
    rw [Int.pow_zero]
    rfl
  | succ d ih =>
    by_cases hn : n = 0
    · subst n
      rw [Int.pow_zero]
      rfl
    rw [Nat.pow_succ] at fits
    have child := ih (n/2) (by omega)
    have h : result (source p015 (d+1) [.i a, .i ((n : Int).fdiv 2)]) = .ok (.i (a^(n/2))) := by
      rw [Int.fdiv_eq_ediv_of_nonneg _ (by decide)]
      exact child
    rw [half_step a n _ (d+1) (by omega) h, Int.fmod_eq_emod_of_nonneg _ (by decide)]
    congr 2
    split
    · rename_i e
      have : (n : Int)%2 = 0 := by simpa using e
      rw [← Int.pow_add]
      congr 1
      omega
    · rename_i e
      have : (n : Int)%2 ≠ 0 := by simpa using e
      rw [Int.mul_comm a, ← Int.pow_succ, ← Int.pow_add]
      congr 1
      omega

theorem p015_spec (a : Int) (n d : Nat) (fits : n < 2^d) :
    result (target p015 (d+1) [.i a,.i n]) = .ok (.i (a^n)) := by
  rw [← p015_preserves, half_power a n d fits]

end PyLean.Synth
