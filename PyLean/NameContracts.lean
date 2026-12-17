import PyLean.Names

namespace PyLean.Names
open Machine Py

set_option maxRecDepth 8192
set_option maxHeartbeats 1500000

/-- Production field names and private names have disjoint domains. -/
theorem field (s : String) :
    result (target d0625 1 [.str s]) = .ok (.b (!s.startsWith "_")) := by
  rw [← d0625_preserves]
  rfl

theorem privateAttr (s : String) :
    result (target d0655 1 [.str s]) =
      .ok (.b (s.startsWith "_" && !s.startsWith "__")) := by
  rw [← d0655_preserves]
  let compute := fun (a b : Bool) =>
    result (eval (seq [ret (cond (lit (.b a)) (call "not" [lit (.b b)]) (lit (.b a)))]) {})
  change compute (s.startsWith "_") (s.startsWith "__") = _
  cases s.startsWith "_" <;> rfl

theorem disjoint (s : String) :
    ¬(result (d0625Src 1 [.str s]) = .ok (.b true) ∧
      result (d0655Src 1 [.str s]) = .ok (.b true)) := by
  rw [d0625_preserves, d0655_preserves, field, privateAttr]
  cases s.startsWith "_" <;> simp

end PyLean.Names
