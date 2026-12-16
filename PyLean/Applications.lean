import PyLean.Programs
open PyLean.Machine PyLean.Py
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

namespace PyLean.Apps

private def condNeg : E := op "Lt" (varE "position") (lit (.i 0))
private def rhs : E := op "FloorDiv" (op "Mult" (varE "position")
    (op "Add" (varE "position") (lit (.i 1)))) (lit (.i 2))
private def finalStep (s : S) : R := result (eval (ret rhs) s)
private def initN (n : Int) := enter ["position"] [.i n]
private theorem cmp (n : Int) : readE condNeg (initN n) = .ok (.b (decide (n < 0))) := by rfl

theorem triangular (n : Int) :
    result (target p036 1 [.i n]) =
      if n < 0 then .error "ValueError" else .ok (.i ((n * (n+1)).fdiv 2)) := by
  rw [← p036_preserves]
  change finalStep (eval (branch condNeg (seq [fail "ValueError"]) (seq [])) (initN n)) = _
  have hh : active (initN n) = true := rfl
  simp only [branch, eval, hh, ↓reduceIte, step, cmp]
  by_cases h : n < 0
  · rw [decide_eq_true h, ite_eq_left h]; rfl
  · rw [decide_eq_false h, ite_eq_right h]; rfl

theorem triangular_successor (n : Nat) :
    result (source p036 1 [.i (n+1)]) = .ok (.i ((n : Int)*(n+1)/2 + n+1)) := by
  rw [p036_preserves, triangular, ite_eq_right (by omega)]
  congr 2
  simp [Int.add_mul, Int.mul_add, Int.fdiv_eq_ediv_of_nonneg]
  omega

private def signTest : E := op "Lt" (varE "num") (lit (.i 0))
private def signInit (n : Int) := enter ["num"] [.i n]
private def signLast (s : S) :=
  result (eval (ret (cond (varE "num") (lit (.i 1)) (lit (.i 0)))) s)
private theorem signCmp (n : Int) :
    readE signTest (signInit n) = .ok (.b (decide (n < 0))) := rfl

theorem signum (n : Int) :
    result (target p056 1 [.i n]) =
      .ok (.i (if n < 0 then -1 else if n = 0 then 0 else 1)) := by
  rw [← p056_preserves]
  change signLast (eval (branch signTest (seq [ret (call "neg" [lit (.i 1)])])
    (seq [])) (signInit n)) = _
  have hh : active (signInit n) = true := rfl
  simp only [branch, eval, hh, ↓reduceIte, step, signCmp]
  by_cases h : n < 0
  · rw [decide_eq_true h, ite_eq_left h]; rfl
  · rw [decide_eq_false h, ite_eq_right h]
    by_cases e : n = 0
    · subst n; rfl
    · rw [ite_eq_right e]
      let t := store (signInit n) "$cond" (.b false)
      change result {t with done := some (cond (varE "num") (lit (.i 1)) (lit (.i 0)) t)} = _
      have c : cond (varE "num") (lit (.i 1)) (lit (.i 0)) t = .ok (.i 1) := by
        have readNum : readE (varE "num") t = .ok (.i n) := rfl
        simp [Py.cond, readNum, truth, e, lit, Except.bind, Bind.bind]
      rw [c]
      rfl

theorem signum_range (n : Int) :
    ∃ k : Int, result (source p056 1 [.i n]) = .ok (.i k) ∧ -1 ≤ k ∧ k ≤ 1 := by
  rw [p056_preserves, signum]
  refine ⟨_,rfl,?_⟩
  split <;> first | omega | (split <;> omega)

theorem alias_record (n inc : Int) :
    result (source update 1 [.fields true [("sbalance",n)],.i inc]) = .ok (.i (n+inc)) := by
  rfl

theorem exception_keeps_write :
    let s := source post 1 [.fields false [("sbalance",5)],.i (-3)]
    result s = .error "ValueError" ∧
    resolve s (.ref 0) = .fields false [("sbalance",2)] := by
  exact ⟨rfl,rfl⟩

end PyLean.Apps
