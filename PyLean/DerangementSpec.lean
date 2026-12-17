import PyLean.Subfactorial

namespace PyLean.Text.PairLoop.Derangement
open Generated

/-- The standard recurrence splits on whether the distinguished element
belongs to a two-cycle. Both branches have n+1 choices of its successor. -/
def count : Nat → Nat
  | 0 => 1
  | 1 => 0
  | n+2 => (n+1) * (count (n+1) + count n)

theorem agrees : ∀ n : Nat, seq n = (count n : Int)
  | 0 => rfl
  | 1 => rfl
  | n+2 => by
    rw [seq, count, agrees n, agrees (n+1)]
    simp [Int.mul_add]

theorem exact_count (n : Nat) :
    semantics original n = some (.ok ↑(count n)) ∧ target program n = .ok ↑(count n) := by
  rw [← agrees]
  exact ⟨value n, application n⟩

theorem positive (n : Nat) : 0 < count (n+2) := by
  induction n with
  | zero => decide
  | succ n ih =>
    rw [count]
    exact Nat.mul_pos (by omega) (Nat.add_pos_left ih _)
end PyLean.Text.PairLoop.Derangement
