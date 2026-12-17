import PyLean.Rounding

namespace PyLean.Py

/-- Numerators on a common positive dyadic denominator. The numerator of
    fmod is obtained by truncation before correcting the divisor sign. -/
def residual (a b : Int) (d e : Nat) : Int := (a * e).tmod (b * d)

theorem residual_identity (a b : Int) (d e : Nat) :
    b * d * ((a * e).tdiv (b * d)) + residual a b d e = a * e := by
  exact Int.mul_tdiv_add_tmod _ _

/-- Finite Python-style float divmod. Compute the C-style remainder on
    binary rationals, then perform the quotient correction in binary64. -/
def floatPart (floorDiv : Bool) (a b : Float) : R := do
  if b == 0 then throw "ZeroDivisionError"
  if !a.isFinite || !b.isFinite then throw "!nonfinite divmod"
  let (x,d) ← dyadic a
  let (y,e) ← dyadic b
  let z := residual x y d e
  let r ← ratio z (↑d * ↑e)
  let flip := r != 0 && ((r < 0) != (b < 0))
  if !floorDiv then
    if r == 0 then return .f (if b < 0 then -0.0 else 0.0)
    return .f (if flip then r+b else r)
  let q := (a-r)/b
  let div := if flip then q-1 else q
  if div == 0 then
    let sign := (a/b).toBits.toNat / 2^63
    return .f (Float.ofBits (sign * 2^63).toUInt64)
  let fl := div.floor
  return .f (if div - fl > 0.5 then fl+1 else fl)

def divmodE (name : String) (a b : E) : E := fun s => do
  let x ← readE a s
  let y ← readE b s
  if kind x == "float" || kind y == "float" then
    floatPart (name == "FloorDiv") (← asFloat x) (← asFloat y)
  else extendedBinary name x y

theorem zero_divisor (floorDiv : Bool) (a b : Float) (zero : (b == 0) = true) :
    floatPart floorDiv a b = .error "ZeroDivisionError" := by
  unfold floatPart
  rw [ite_eq_left zero]
  rfl

/-- A list of one-character strings can use its original string for
    read-only length and indexing. The front end checks non-escape. -/
def characters (s : String) := s.toList.map String.singleton

theorem character_length (s : String) : (characters s).length = s.length := by
  simp [characters, String.length_toList]

theorem character_get (s : String) (j : Nat) :
    (characters s)[j]? = s.toList[j]?.map String.singleton := by
  simp [characters]

/-- Neumaier compensation after a Python generator accumulator becomes a float.
    Integer terms in a floating sum follow the 64-bit long fast path. -/
def compensated (total : V × Float) (v : V) : Except String (V × Float) := do
  let (t,c) := total
  match t,v with
  | .f a, .f b =>
    let t₁ := a+b
    let lost := if a.abs >= b.abs then (a-t₁)+b else (b-t₁)+a
    return (.f t₁,c+lost)
  | .f _, .i b =>
    if b < -(2^63) || b ≥ 2^63 then throw "!wide mixed sum"
    return (← extendedBinary "Add" t v, c)
  | _, _ => return (← extendedBinary "Add" t v, c)

def sumE (x : String) (items pred value : E) : E := fun s => do
  let vs ← match ← readE items s with
    | .vec xs => pure (xs.map V.i)
    | .str t => pure (t.toList.map (fun c => V.str (String.singleton c)))
    | _ => throw "!iterable"
  let add (acc : V × Float) (v : V) : Except String (V × Float) := do
    let t := store s x v
    if truth (← readE pred t) then compensated acc (← readE value t) else return acc
  let (a,c) ← vs.foldlM add (.i 0,0)
  if let .f t := a then
    if c != 0 && c.isFinite then return .f (t+c)
  return a

end PyLean.Py
