import PyLean.Runtime

namespace PyLean.Py
open Machine

/-- A finite binary64 value as a signed dyadic rational. The sign of zero
    is preserved by the ordinary float path. Integer conversions drop it. -/
def dyadic (x : Float) : Except String (Int × Nat) := do
  if x.isNaN then throw "ValueError"
  if x.isInf then throw "OverflowError"
  let b := x.toBits.toNat
  let e := b / (2^52) % 2048
  let significand : Nat := b % (2^52) + (if e = 0 then 0 else 2^52)
  let n : Int := ↑(significand <<< (e - 1075))
  return (if b ≥ 2^63 then -n else n, 2^(1075 - max e 1))

def integerRound (mode : String) (x : Float) : R := do
  let (n,d) ← dyadic x
  let q := n.natAbs / d
  let r := n.natAbs % d
  let add := match mode with
    | "math.ceil" => n > 0 && r != 0
    | "math.floor" => n < 0 && r != 0
    | "round" => bump q r d
    | _ => false
  let m : Int := ↑(if add then q+1 else q)
  return .i (if n < 0 then -m else m)

/-- Compare without lossy conversion of the arbitrarily large integer. -/
def compareMixed (op : String) (x : Float) (i : Int) (swap : Bool) : R := do
  if x.isNaN then return .b (op == "NotEq")
  let (n,m) ← if x.isInf then pure (if x < 0 then (-1 : Int) else 1, (0 : Int))
    else do
      let (a,b) ← dyadic x
      pure (a,i*b)
  if swap then intOp op m n else intOp op n m

def extendedBinary (name : String) (x y : V) : R := do
  if ["Eq","NotEq","Lt","Gt","LtE","GtE"].contains name then
    match x,y with
    | .fields false a,.fields false b =>
      if name != "Eq" && name != "NotEq" then throw "TypeError"
      let same := a.length == b.length && a.all (fun p => b.lookup p.1 == some p.2)
      return .b (if name == "Eq" then same else !same)
    | .i i,.f b => return ← compareMixed name b i true
    | .f b,.i i => return ← compareMixed name b i false
    | .str s,.str t =>
      return ← intOp name (if s < t then -1 else if s == t then 0 else 1) 0
    | _,_ => pure ()
  match name,x,y with
  | "Is",x,.nil => return .b (x == .nil)
  | "IsNot",x,.nil => return .b (x != .nil)
  | "Add",.str a,.str b => return .str (a ++ b)
  | "In",.str a,.str b => return .b (b.contains a)
  | "NotIn",.str a,.str b => return .b (!b.contains a)
  | "Mult",.i n,.vec xs => binary name (.vec xs) (.i n)
  | "Mult",.str a,.i n | "Mult",.i n,.str a =>
    if n.toNat * (a.length+1) > 100000 then throw "!size"
    return .str (String.join (List.replicate n.toNat a))
  | "BitAnd",.b p,.b q => return .b (p && q)
  | "BitOr",.b p,.b q => return .b (p || q)
  | "BitXor",.b p,.b q => return .b (p != q)
  | _,_,_ => binary name x y

def binE (name : String) (a b : E) : E := fun s => do
  extendedBinary name (← readE a s) (← readE b s)

def cut (len : Nat) (a b c : V) : Except String (List Nat) := do
  let stride ← if c == .nil then pure (1 : Int) else asInt c
  if stride == 0 then throw "ValueError"
  let l : Int := ↑len
  let pos := decide (0 < stride)
  let lo := if pos then 0 else -1
  let hi := if pos then l else l-1
  let bound (v : V) (d : Int) : Except String Int := do
    if v == .nil then return d
    let i ← asInt v
    return max lo (min hi (if i < 0 then i+l else i))
  let x ← bound a (if pos then 0 else l-1)
  let y ← bound b (if pos then l else -1)
  let distance := (if pos then y-x else x-y).toNat
  let k := (distance + stride.natAbs - 1) / stride.natAbs
  return (List.range k).map (fun j => (x + ↑j * stride).toNat)

def extra (name : String) (args : List V) : R := do
  match name,args with
  | "powmod",[x,y,z] =>
    let a ← asInt x
    let n ← asInt y
    let m ← asInt z
    if m == 0 then throw "ValueError"
    if n < 0 then throw "!inverse"
    if n > 10000 then throw "!size"
    return .i ((List.range n.toNat).foldl (fun acc _ => (acc*a).fmod m) ((1:Int).fmod m))
  | "intVector",xs => return .vec (← xs.mapM fun v => do
      let .i n := v | throw "!list element"
      return n)
  | "math.pow",[x,y] =>
    let a ← asFloat x
    let b ← asFloat y
    if a == 0 && b < 0 && b.isFinite then throw "ValueError"
    let c := a.pow b
    if c.isNaN && !a.isNaN && !b.isNaN then throw "ValueError"
    if c.isInf && a.isFinite && b.isFinite then throw "OverflowError"
    return .f c
  | "pos",[.f x] => return .f x
  | "pos",[x] => return .i (← asInt x)
  | "slice",[.vec xs,a,b,c] => return .vec ((← cut xs.length a b c).map (fun j => xs[j]!))
  | "slice",[.str t,a,b,c] =>
    let xs := t.toList
    return .str (String.ofList ((← cut xs.length a b c).map (fun j => xs[j]!)))
  | "len",[.str s] => return .i s.length
  | "item",[.str t,j] =>
    let xs := t.toList
    let k ← indexOf (List.replicate xs.length 0) (← asInt j)
    return .str (String.singleton xs[k]!)
  | "ord",[.str s] =>
    let [c] := s.toList | throw "TypeError"
    return .i c.toNat
  | "chr",[.i n] =>
    if n < 0 || n > 1114111 then throw "ValueError"
    if n ≥ 55296 && n ≤ 57343 then throw "!surrogate"
    return .str (String.singleton (Char.ofNat n.toNat))
  | "str",[.str x] => return .str x
  | "str",[.i x] => return .str (toString x)
  | "str",[.b b] => return .str (if b then "True" else "False")
  | "str",[.nil] => return .str "None"
  | "str",_ => throw "!format"
  | "int",[.str s] =>
    let some n := s.trimAscii.toString.toInt? | throw "!decimal syntax"
    return .i n
  | "int",[.f x] | "round",[.f x] | "math.floor",[.f x] | "math.ceil",[.f x]
  | "math.trunc",[.f x] => integerRound name x
  | "round",[.i x] | "math.floor",[.i x] | "math.ceil",[.i x] | "math.trunc",[.i x] => return .i x
  | "math.isfinite",[x] => return .b (← asFloat x).isFinite
  | "math.isnan",[x] => return .b (← asFloat x).isNaN
  | "math.isinf",[x] => return .b (← asFloat x).isInf
  | "math.gcd",[x,y] => return .i (Nat.gcd (← asInt x).natAbs (← asInt y).natAbs)
  | "math.factorial",[.i x] =>
    if x < 0 then throw "ValueError"
    if x > 10000 then throw "!size"
    return .i ((List.range x.toNat).foldl (fun r (i : Nat) => r * (Int.ofNat i+1)) (1:Int))
  | "divmod",[x,y] =>
    let a ← asInt x
    let b ← asInt y
    if b == 0 then throw "ZeroDivisionError"
    return .vec [a.fdiv b,a.fmod b]
  | "reversed",[.vec xs] => return .vec xs.reverse
  | "reversed",[.str s] => return .str (String.ofList s.toList.reverse)
  | "lower",[.str s] | "upper",[.str s] | "strip",[.str s] | "isdigit",[.str s] | "isalpha",[.str s] =>
    if s.toList.any (fun c => c.toNat > 127) then throw "!unicode"
    match name with
    | "lower" => return .str s.toLower
    | "upper" => return .str s.toUpper
    | "strip" =>
      let ws := fun (c : Char) => c.toNat == 32 || (9 ≤ c.toNat && c.toNat ≤ 13) || (28 ≤ c.toNat && c.toNat ≤ 31)
      return .str (String.ofList (((s.toList.dropWhile ws).reverse.dropWhile ws).reverse))
    | _ => return .b (!s.isEmpty && s.toList.all (if name == "isdigit" then Char.isDigit else Char.isAlpha))
  | "startswith",[.str s,.str t] => return .b (s.startsWith t)
  | "endswith",[.str s,.str t] => return .b (s.endsWith t)
  | "get",[.fields false xs,k,d] =>
    let some n := xs.lookup (← keyOf k) | return d
    return .i n
  | _,_ => intrinsic name args

def callE (name : String) (xs : List E) : E := fun s => do
  extra name (← xs.mapM (readE · s))

/-- Read-only iterator. The predicate runs before the body, only once per element. -/
def iterE (mode x : String) (items pred value : E) : E := fun s => do
  let vs ← match ← readE items s with
    | .vec xs => pure (xs.map V.i)
    | .str t => pure (t.toList.map (fun c => V.str (String.singleton c)))
    | _ => throw "!iterable"
  let one (v : V) : Except String (Option V) := do
    let t := store s x v
    if truth (← readE pred t) then return some (← readE value t)
    return none
  match mode with
  | "all" => return .b (← vs.allM (fun v => do return ((← one v).map truth).getD true))
  | "any" => return .b (← vs.anyM (fun v => do return ((← one v).map truth).getD false))
  | "sum" => vs.foldlM (fun a v => do
      let some y ← one v | return a
      extendedBinary "Add" a y) (.i 0)
  | _ =>
    let ys ← vs.mapM one
    extra "intVector" (ys.filterMap id)

/-- Exception handlers preserve the heap and clear only matching exceptions. -/
def catchE (tags : List String) (handler : C) : C :=
  .branch (fun s => match s.done with
    | some (.error e) => e.toList.head? != some '!' && (tags.contains e || tags.contains "Exception")
    | _ => false) (.seq (.step (fun s => {s with done := none})) handler) (.step id)

def resetCtrl (tag : String) : C := .step fun s => match s.done with
  | some (.error e) => if e == tag then {s with done := none} else s
  | _ => s

def eachE (limit : Nat) (tag x : String) (items : E) (body : C) : C :=
  let i := tag ++ "index"
  let a := tag ++ "items"
  seq [assign [i,a] [lit (.i 0),items],loop limit tag
       (binE "Lt" (varE i) (callE "len" [varE a]))
       (seq [assign [x] [callE "item" [varE a,varE i]],body,resetCtrl "!continue",
             assign [i] [binE "Add" (varE i) (lit (.i 1))]]),resetCtrl "!break"]

/-- Read-only helper call. Reattach references into the caller heap for
    returned parameters. Locally allocated results cross by value. -/
def preserveRef (f : List V → S) (xs : List E) : E := fun s => do
  let args ← xs.mapM (fun e => e s)
  let t := f (args.map (resolve s))
  let retVal ← t.done.getD (.ok .nil)
  if let .ref _ := retVal then
    if let some pair := (t.inputs.zip args).find? (fun p => p.1 == retVal) then
      return pair.2
  return resolve t retVal

/-- Name augmentation mutates a list in place, preserving every alias. -/
def augment (x name : String) (rhs : E) (helper : Bool) : C := step fun s =>
  match varE x s, binE name (varE x) rhs s with
  | .ok (.ref a),.ok (.vec ys) =>
    if helper then stop s "!effectful helper" else write s a (.vec ys)
  | _,.ok v => bindVar s x v
  | _,.error e => stop s e

def mutateE (obj : E) (key : Option E) (v : E) (pop : Bool) : C :=
  let check : E := fun s => do
    let x ← readE v s
    if pop then return x
    let .i n := x | throw "!element type"
    return .i n
  mutate obj key check pop

def unpackE (ks : List String) (rhs : E) : C := step fun s =>
  match readE rhs s with
  | .error e => stop s e
  | .ok v =>
    let put := fun (ys : List V) =>
      if ys.length != ks.length then stop s "ValueError" else
      (ks.zip ys).foldl (fun t (k,y) => bindVar t k y) s
    match v with
    | .vec ys => put (ys.map V.i)
    | .str x => put (x.toList.map (fun c => V.str (String.singleton c)))
    | _ => stop s "!unpack"

def reorder (x : E) (sort : Bool) : C := step fun s =>
  match x s with
  | .ok (.ref a) => match resolve s (.ref a) with
    | .vec xs => write s a (.vec (if sort then xs.mergeSort else xs.reverse))
    | _ => stop s "!reorder"
  | _ => stop s "!reference"

/-- Encode repeated mutable arguments by a backward link, preserving input identity. -/
def enterShared (params : List String) (args : List V) : S :=
  if params.length != args.length then stop {} "TypeError" else
  (params.zip args).foldl (fun s (x,v) =>
    let t := match v with
      | .ref a => if a < s.fresh then store s x v else stop s "!bad reference"
      | _ => bindVar s x v
    {t with inputs := t.inputs ++ [(t.env.lookup x).getD .nil]}) ({} : S)

def routineE (params : List String) (f : (List V → S) → C) : Fn :=
  ⟨enterShared params, f, id, stop {} "!recursion"⟩

theorem aliased_inputs (a b : Int) :
    let t := enterShared ["x","y"] [.vec [a], .ref 0]
    let u := write t 0 (.vec [b])
    resolve u ((u.env.lookup "x").getD .nil) = .vec [b] ∧
    resolve u ((u.env.lookup "y").getD .nil) = .vec [b] := by
  exact ⟨rfl,rfl⟩

theorem caught_write (s : S) (a : Nat) (v : V) :
    let t := stop (write s a v) "ValueError"
    let u := eval (catchE ["ValueError"] (seq [])) t
    resolve u (.ref a) = v ∧ u.done = none := by
  simp [catchE, seq, eval, stop, resolve, write]
  <;> decide

def encode (v : V) : String := match v with
  | .str x => "s" ++ toString (x.toList.map Char.toNat)
  | _ => showV v

def displayE (s : S) : String :=
  let answer := match result s with
    | .error e => "error " ++ e
    | .ok v => encode v
  String.intercalate "|" (answer :: s.inputs.map (encode ∘ resolve s))

end PyLean.Py
