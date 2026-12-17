import PyLean.Compiler

namespace PyLean.Py

/-- A scalar element or an explicit heap link in a heterogeneous list. -/
inductive Cell where
  | i (n : Int)
  | f (x : Float)
  | b (p : Bool)
  | str (s : String)
  | ref (address : Nat)
  | nil
  deriving Repr, BEq

inductive V where
  | i (n : Int)
  | f (x : Float)
  | b (p : Bool)
  | str (s : String)
  | vec (items : List Int)
  | cells (items : List Cell)
  | rows (items : List (List Int))
  | fields (object : Bool) (items : List (String × Int))
  | ref (address : Nat)
  | nil
  deriving Repr, BEq

abbrev R := Except String V
def asInt : V → Except String Int
  | .i n => .ok n
  | .b p => .ok (if p then 1 else 0)
  | _ => .error "TypeError"

def bump (q r d : Nat) : Bool :=
  decide (r+r > d) || (r+r == d && q%2 == 1)

theorem nearest (q r d : Nat) (valid : r < d) :
    (if bump q r d then d-r else r) ≤
    (if bump q r d then r else d-r) ∧
    (r+r = d → (if bump q r d then q+1 else q)%2 = 0) := by
  by_cases h : bump q r d = true
  · simp [h]
    simp [bump] at h
    omega
  · simp [h]
    simp [bump] at h
    omega

/-- Binary64 conversion of a rational. Keep both operands exact through the
    final rounding, including ties to even, signed zero and subnormals. -/
def ratio (a b : Int) : Except String Float := do
  if b == 0 then throw "ZeroDivisionError"
  let sign : Nat := if decide (a < 0) != decide (b < 0) then 2^63 else 0
  let n := a.natAbs
  let d := b.natAbs
  if n == 0 then return Float.ofBits sign.toUInt64
  let k : Int := ↑n.log2 - ↑d.log2
  let e := if (n <<< (-k).toNat) < (d <<< k.toNat) then k-1 else k
  if e > 1023 then throw "OverflowError"
  let shift := 52 - max e (-1022)
  let x := n <<< shift.toNat
  let y := d <<< (-shift).toNat
  let q := x / y
  let rounded := if bump q (x%y) y then q+1 else q
  let mag := ((e+1022).toNat <<< 52) + rounded
  if mag ≥ (2047 <<< 52) then throw "OverflowError"
  return Float.ofBits (sign+mag).toUInt64

def asFloat : V → Except String Float
  | .f x => .ok x
  | v => do
    let i ← asInt v
    if i.natAbs > 2^53 then return ← ratio i 1
    return i.toFloat

def truth : V → Bool
  | .b p => p
  | .i n => n != 0
  | .f f => f != 0
  | .vec xs => !xs.isEmpty
  | .cells xs => !xs.isEmpty
  | .rows xs => !xs.isEmpty
  | .str s => !s.isEmpty
  | .fields obj xs => obj || !xs.isEmpty
  | .nil => false
  | .ref _ => true

def kind : V → String
  | .i _ => "int"
  | .f _ => "float"
  | .b _ => "bool"
  | .str _ => "str"
  | .vec _ | .cells _ | .rows _ => "list"
  | .fields obj _ => if obj then "object" else "dict"
  | .nil => "NoneType"
  | .ref _ => "!ref"

def intOp (op : String) (a b : Int) : R := do
  if (op == "FloorDiv" || op == "Mod") && b == 0 then throw "ZeroDivisionError"
  if (op == "LShift" || op == "RShift") && b < 0 then throw "ValueError"
  if (op == "LShift" || op == "Pow") && b > 100000 then throw "!size"
  match op with
  | "Add" => return .i (a+b)
  | "Sub" => return .i (a-b)
  | "Mult" => return .i (a*b)
  | "FloorDiv" => return .i (a.fdiv b)
  | "Mod" => return .i (a.fmod b)
  | "LShift" => return .i (a <<< b.toNat)
  | "RShift" => return .i (a >>> b.toNat)
  | "Pow" => return .i (a ^ b.toNat)
  | "Lt" => return .b (a < b)
  | "Gt" => return .b (a > b)
  | "LtE" => return .b (a ≤ b)
  | "GtE" => return .b (a ≥ b)
  | "Eq" => return .b (a == b)
  | "NotEq" => return .b (a != b)
  | _ =>
    -- Two's complement with a sign bit above both operands.
    let m : Int := 2 ^ (a.natAbs.log2 + b.natAbs.log2 + 3)
    let x := (a % m).toNat
    let y := (b % m).toNat
    let z : Int ← match op with
      | "BitAnd" => pure ↑(x &&& y)
      | "BitOr" => pure ↑(x ||| y)
      | "BitXor" => pure ↑(x ^^^ y)
      | _ => throw "!operator"
    return .i (if 2*z ≥ m then z-m else z)

def floatOp (op : String) (a b : Float) : R := do
  match op with
  | "Add" => return .f (a+b)
  | "Sub" => return .f (a-b)
  | "Mult" => return .f (a*b)
  | "Div" =>
    if b == 0 then throw "ZeroDivisionError"
    return .f (a/b)
  | "Pow" =>
    if a == 0 && b < 0 then throw "ZeroDivisionError"
    if a < 0 && b.floor != b then throw "!complex"
    let z := a.pow b
    if z.isInf && a.isFinite && b.isFinite then throw "OverflowError"
    return .f z
  | "Lt" => return .b (a < b)
  | "Gt" => return .b (a > b)
  | "LtE" => return .b (a ≤ b)
  | "GtE" => return .b (a ≥ b)
  | "Eq" => return .b (a == b)
  | "NotEq" => return .b (a != b)
  | _ => throw "!float operator"

def binary (op : String) (x y : V) : R := do
  if op == "Div" && kind x != "float" && kind y != "float" then
    return .f (← ratio (← asInt x) (← asInt y))
  if op == "In" || op == "NotIn" then
    match y with
    | .vec xs =>
      if let .f z := x then
        if xs.any (fun i => i.natAbs > 2^53) then throw "!comparison"
        return .b (xs.any (fun i => i.toFloat == z) == (op == "In"))
      return .b (xs.contains (← asInt x) == (op == "In"))
    | .fields false xs =>
      let k ← match x with
        | .str s => pure ("s" ++ s)
        | .i i => pure ("i" ++ toString i)
        | _ => throw "!key"
      return .b ((xs.lookup k).isSome == (op == "In"))
    | _ => throw "!membership"
  if op == "Mult" then
    if let .vec xs := x then
      let n := (← asInt y).toNat
      if n * xs.length > 100000 || n > 100000 then throw "!size"
      return .vec (List.replicate n xs).flatten
  if op == "Add" then
    if let (.vec xs,.vec ys) := (x,y) then return .vec (xs ++ ys)
  if op == "Eq" || op == "NotEq" then
    if !(["int","float","bool"].contains (kind x) && ["int","float","bool"].contains (kind y)) then
      return .b ((x == y) == (op == "Eq"))
  if kind x == "float" || kind y == "float" || op == "Div" ||
      (op == "Pow" && (match y with | .i n => decide (n < 0) | _ => false)) then
    return ← floatOp op (← asFloat x) (← asFloat y)
  intOp op (← asInt x) (← asInt y)

def indexOf (xs : List Int) (n : Int) : Except String Nat := do
  let j := if n < 0 then n + xs.length else n
  if j < 0 || j.toNat ≥ xs.length then throw "IndexError"
  return j.toNat

def keyOf : V → Except String String
  | .str s => .ok ("s" ++ s)
  | .i n => .ok ("i" ++ toString n)
  | _ => .error "!key"

def getItem (x y : V) : R := do
  match x with
  | .vec xs => return .i (xs[(← indexOf xs (← asInt y))]!)
  | .fields obj xs =>
    let some n := xs.lookup (← keyOf y) | throw (if obj then "AttributeError" else "KeyError")
    return .i n
  | _ => throw "TypeError"

/-- Successor toward positive infinity for binary64 values. -/
def nextUp (x : Float) : Float :=
  if x.isNaN || (x.isInf && x > 0) then x
  else if x == 0 then Float.ofBits 1
  else Float.ofBits (if x < 0 then x.toBits - 1 else x.toBits + 1)

def intrinsic (name : String) (vs : List V) : R := do
  match name, vs with
  | "not", [x] => return .b (!truth x)
  | "bool", [x] => return .b (truth x)
  | "isinstance", [x,.str tags] =>
    let ts := tags.splitOn ","
    return .b (ts.contains (kind x) || (kind x == "bool" && ts.contains "int"))
  | "neg", [.f x] => return .f (-x)
  | "neg", [x] => return .i (-(← asInt x))
  | "invert", [x] => return .i (-(← asInt x)-1)
  | "abs", [.f x] => return .f x.abs
  | "abs", [x] => return .i (← asInt x).natAbs
  | "float", [x] => return .f (← asFloat x)
  | "int", [.f x] =>
    if x.isNaN then throw "ValueError"
    if x.isInf then throw "OverflowError"
    if x.abs > 9007199254740992 then throw "!integer conversion"
    return .i x.toInt64.toInt
  | "int", [x] => return .i (← asInt x)
  | "len", [.vec xs] => return .i xs.length
  | "len", [.fields false xs] => return .i xs.length
  | "item", [x,y] => getItem x y
  | "pow", [x,y] => binary "Pow" x y
  | "vec", xs => return .vec (← xs.mapM asInt)
  | "list", [.vec xs] => return .vec xs
  | "count", [.vec xs,x] => return .i (xs.count (← asInt x))
  | "all", [.vec xs] => return .b (xs.all (· != 0))
  | "any", [.vec xs] => return .b (xs.any (· != 0))
  | "sorted", [.vec xs] => return .vec xs.mergeSort
  | "tail", [.vec xs,.i n] =>
    return .vec (xs.drop (if n < 0 then (n+xs.length).toNat else n.toNat))
  | "math.pow", [x,y] => floatOp "Pow" (← asFloat x) (← asFloat y)
  | "sum", [.vec xs] => return .i xs.sum
  | "range", xs =>
    let (a,b,d) ← match (← xs.mapM asInt) with
      | [n] => pure (0,n,1)
      | [l,h] => pure (l,h,1)
      | [l,h,d] => pure (l,h,d)
      | _ => throw "TypeError"
    if d == 0 then throw "ValueError"
    let n := (-((a-b).fdiv d)).toNat
    if n > 100000 then throw "!size"
    return .vec ((List.range n).map fun j => a + Int.ofNat j*d)
  | "min", xs | "max", xs =>
    let ys ← match xs with
      | [.vec l] => pure (l.map V.i)
      | [_] => throw "TypeError"
      | _ => pure xs
    let x::rest := ys | throw "ValueError"
    rest.foldlM (fun acc y => do
      let p ← binary (if name == "min" then "Lt" else "Gt") y acc
      return if truth p then y else acc) x
  | "math.sqrt",[x] =>
    let a ← asFloat x
    if a < 0 then throw "ValueError"
    return .f a.sqrt
  | "math.sin",[x] => return .f (← asFloat x).sin
  | "math.cos",[x] => return .f (← asFloat x).cos
  | "math.radians",[x] => return .f ((← asFloat x) * (3.141592653589793 / 180))
  | "math.degrees",[x] => return .f ((← asFloat x) * (180 / 3.141592653589793))
  | "math.nextafter",[x,.f y] =>
    if !(y.isInf && y > 0) then throw "!direction"
    return .f (nextUp (← asFloat x))
  | _,_ => throw ("!intrinsic " ++ name)

end PyLean.Py
