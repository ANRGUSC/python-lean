import PyLean.Collections

namespace PyLean.Py

/-- Iterate without allocating a list. Preserve every intermediate error. -/
def stream {α : Type} (f : α → Int → Except String α) (stride : Int) :
    Nat → Int → α → Except String α
  | 0, _, z => .ok z
  | n+1, i, z =>
    match f z i with
    | .ok t => stream f stride n (i+stride) t
    | .error e => .error e

/-- Independent reference materialization, including negative strides. -/
def indices (stride : Int) : Nat → Int → List Int
  | 0, _ => []
  | n+1, i => i :: indices stride n (i+stride)

theorem stream_equiv {α : Type} (f : α → Int → Except String α) (step : Int)
    (n : Nat) (i : Int) (z : α) :
    stream f step n i z = (indices step n i).foldlM f z := by
  induction n generalizing i z with
  | zero => rfl
  | succ n ih =>
    rw [stream, indices, List.foldlM_cons]
    cases f z i with
    | error => rfl
    | ok t => exact ih _ t

theorem indices_length (step : Int) (n : Nat) (i : Int) :
    (indices step n i).length = n := by
  induction n generalizing i <;> simp [indices, *]

def reduceRange (args : List E) (sum : S → Int → Except String Int) : E := fun s => do
  let bounds ← args.mapM fun e => do asInt (← readE e s)
  let (a,b,d) ← match bounds with
    | [b] => pure (0,b,1)
    | [a,b] => pure (a,b,1)
    | [a,b,d] => pure (a,b,d)
    | _ => throw "TypeError"
  if d == 0 then throw "ValueError"
  let n := (-((a-b).fdiv d)).toNat
  return .i (← stream (fun total i => do return total + (← sum s i)) d n a 0)

/-- A frequent filter in arithmetic reductions. Lookup stays lazy, so an
    empty range does not raise on a missing local or zero divisor. -/
def remainderFilter (lhs rhs : E) (negate : Bool) (s : S) (i : Int) : Except String Int := do
  let a ← readE lhs s
  if i == 0 then throw "ZeroDivisionError"
  let b ← readE rhs s
  match a,b with
  | .i x,.i y => return if (x.fmod i == y) != negate then i else 0
  | _,_ => throw "!integer filter"

theorem remainder_rule (a b i : Int) (s : S) (ok : i ≠ 0) :
    remainderFilter (lit (.i a)) (lit (.i b)) false s i =
      .ok (if a.fmod i = b then i else 0) := by
  change (if i == 0 then (.error "ZeroDivisionError" : Except String Int) else
    .ok (if (a.fmod i == b) != false then i else 0)) = _
  simp [ok]

end PyLean.Py
