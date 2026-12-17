import PyLean.TextFixtures

namespace PyLean.Text
set_option maxRecDepth 8192
set_option maxHeartbeats 8000000

-- Grouping, association, unary minus, signed floor division and lazy evaluation.
private def program (e : String) := "def f(x: int) -> int:\n    return " ++ e

example : semantics (program "x - 3 - 4 * 2") [5] = some (.ok (-6)) := by rfl
example : semantics (program "(x - 3) * 2") [5] = some (.ok 4) := by rfl
example : semantics (program "-x // 3") [7] = some (.ok (-3)) := by rfl
example : semantics (program "x % -3") [7] = some (.ok (-2)) := by rfl
example : semantics (program "1 // x") [0] = some (.error "ZeroDivisionError") := by rfl
example : semantics (program "1 // x if x else 4") [0] = some (.ok 4) := by rfl
example : semantics (program "x") [] = some (.error "TypeError") := by rfl

-- Check malformed signatures, hidden code, free names and unsupported syntax.
example : parse "def f(x: int=7) -> int:\n    return x" = none := by rfl
example : parse "def f(x: int, x: int) -> int:\n    return x" = none := by rfl
example : parse "def f(x: int) -> int:\n    \"\"\"\n    \"\"\"; print(x)\n    return x" = none :=
  by rfl
example : parse (program "y") = none := by rfl
example : parse (program "x ** 2") = none := by rfl
example : parse (program "x\n    return 1") = none := by rfl
example : parse (program "x + 2)") = none := by rfl

-- A changed operation cannot retain a valid check, even if its own lowering is sound.
private def forged : Definition :=
  {finishDef with body := .binary .minus (.name "start") (.name "duration")}

example : parse finishSrc ≠ some forged := by
  intro h
  rw [finish_parse] at h
  cases h

-- Characterize the two shared integer primitives by independent arithmetic constraints.
private def quotient := "def q(x: int, y: int) -> int:\n    return x // y"
private def remainder := "def r(x: int, y: int) -> int:\n    return x % y"

example (x y q r : Int) (h : y ≠ 0) :
    (semantics quotient [x,y] = some (.ok q) ∧ semantics remainder [x,y] = some (.ok r)) ↔
    r + y * q = x ∧ (if 0 < y then 0 ≤ r ∧ r < y else y < r ∧ r ≤ 0) := by
  change (some (compute .floorDiv x y) = some (.ok q) ∧
          some (compute .modulo x y) = some (.ok r)) ↔ _
  simp [compute, h]
  by_cases pos : 0 < y
  · rw [ite_eq_left pos]
    exact Int.fdiv_fmod_unique pos
  · rw [ite_eq_right pos]
    exact Int.fdiv_fmod_unique' (by omega)

end PyLean.Text
