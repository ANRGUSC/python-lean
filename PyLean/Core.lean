import Std

/-! Tiny source language for integer expressions and a reusable lowering rule for
ordered Python loops with an exceptional body. Inputs are finite, values immutable.
The index environment is populated by the generator after checking all bindings. -/

namespace PyLean

/-- A translation certificate is about observations, including any state
one wants the application theorem to constrain. -/
structure Certificate (I O : Type) where
  source : I → O
  target : I → O
  preserves : ∀ i, source i = target i

theorem Certificate.transfer {I O : Type} (c : Certificate I O)
    (spec : I → O → Prop) (i : I) (h : spec i (c.target i)) : spec i (c.source i) := by
  rw [c.preserves]
  exact h

inductive Expr where
  | arg (index : Nat)
  | lit (value : Int)
  | add (x y : Expr)
  | sub (x y : Expr)
  | mul (x y : Expr)

def Expr.eval (env : List Int) : Expr → Int
  | .arg i => env[i]?.getD 0
  | .lit n => n
  | .add x y => x.eval env + y.eval env
  | .sub x y => x.eval env - y.eval env
  | .mul x y => x.eval env * y.eval env

namespace Scan

variable {α β ε : Type} (key : β → Nat)

/-- Source for-loop. None encodes the initial +∞. Assignment is strict. -/
def loop (body : α → Except ε β) : List α → Option β → Except ε (Option β)
  | [], best => .ok best
  | x :: xs, best =>
    match body x with
    | .error e => .error e
    | .ok b => loop body xs (match best with
      | none => some b
      | some old => if key b < key old then some b else some old)

/-- Target chooses the *left* value on equality. -/
def earlier : Option β → Option β → Option β
  | none, b => b
  | a, none => a
  | some a, some b => if key a ≤ key b then some a else some b

/-- Compute a summary of the suffix without a mutable incumbent. -/
def reduce (body : α → Except ε β) : List α → Except ε (Option β)
  | [] => .ok none
  | x :: xs =>
    match body x with
    | .error e => .error e
    | .ok b =>
      match reduce body xs with
      | .error e => .error e
      | .ok r => .ok (earlier key (some b) r)

theorem earlier_assoc (a b c : Option β) :
    earlier key (earlier key a b) c = earlier key a (earlier key b c) := by
  cases a <;> cases b <;> cases c <;> try rfl
  all_goals simp only [earlier]; split <;> split <;> grind

theorem preserves (src dst : α → Except ε β) (h : ∀ x, src x = dst x)
    (xs : List α) (init : Option β) :
    loop key src xs init =
      match reduce key dst xs with
      | .error e => .error e
      | .ok r => .ok (earlier key init r) := by
  induction xs generalizing init with
  | nil => cases init <;> rfl
  | cons x xs ih =>
    rw [loop, reduce, h]
    cases dst x with
    | error => rfl
    | ok b =>
      simp only
      rw [ih]
      have upd : (match init with
        | none => some b
        | some old => if key b < key old then some b else some old) =
          earlier key init (some b) := by
        cases init <;> simp [earlier, Nat.not_lt, ← ite_not (key b < _)]
      rw [upd]
      cases reduce key dst xs <;> simp [earlier_assoc]

theorem compile (src dst : α → Except ε β) (h : ∀ x, src x = dst x) (xs : List α) :
    loop key src xs none = reduce key dst xs := by
  rw [preserves key src dst h]
  cases reduce key dst xs <;> rfl

/-- Application lemma. The returned value is attained, not just a lower bound. -/
theorem minimum (body : α → Except ε β) (f : α → β) (xs : List α)
    (hne : xs ≠ []) (total : ∀ a ∈ xs, body a = .ok (f a)) :
    ∃ a ∈ xs, reduce key body xs = .ok (some (f a)) ∧
      ∀ b ∈ xs, key (f a) ≤ key (f b) := by
  induction xs with
  | nil => contradiction
  | cons x xs ih =>
    rw [reduce, total x (by simp)]
    by_cases empty : xs = []
    · subst xs
      exact ⟨x, by simp, rfl, by simp⟩
    obtain ⟨a, ha, eq, low⟩ := ih empty (fun b hb => total b (by simp [hb]))
    simp only [eq, earlier]
    split
    · rename_i h
      exact ⟨x, by simp, rfl, by
        intro b hb
        rcases List.mem_cons.mp hb with rfl | hb
        · exact Nat.le_refl _
        · exact Nat.le_trans h (low b hb)⟩
    · rename_i h
      exact ⟨a, by simp [ha], rfl, by
        intro b hb
        rcases List.mem_cons.mp hb with rfl | hb
        · exact Nat.le_of_not_ge h
        · exact low b hb⟩

end Scan
end PyLean
