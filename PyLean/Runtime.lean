import PyLean.Values

namespace PyLean.Py
open Machine

structure S where
  env : List (String × V) := []
  heap : List (Nat × V) := []
  fresh : Nat := 0
  inputs : List V := []
  done : Option R := none

abbrev E := S → R
abbrev C := Cmd S
abbrev Fn := Module (σ := S) (List V) S

def resolve (s : S) : V → V
  | .ref a => (s.heap.lookup a).getD .nil
  | v => v

def store (s : S) (x : String) (v : V) : S :=
  {s with env := (x,v) :: s.env.filter (fun pair => pair.1 != x)}

def write (s : S) (a : Nat) (v : V) : S :=
  {s with heap := (a,v) :: s.heap.filter (fun pair => pair.1 != a)}

/-- Rows produced by a fresh-list comprehension receive distinct addresses. -/
def allocateRows (s : S) (rows : List (List Int)) : S × List Cell :=
  let out := rows.foldl (fun (acc : S × List Cell) row =>
    let a := acc.1.fresh
    let t := write acc.1 a (.vec row)
    ({ t with fresh := a+1 }, Cell.ref a :: acc.2)) (s, [])
  (out.1, out.2.reverse)

def bindVar (s : S) (x : String) (v : V) : S :=
  match v with
  | .rows rows =>
    let (t,links) := allocateRows s rows
    let u := write t t.fresh (.cells links)
    store {u with fresh := t.fresh + 1} x (.ref t.fresh)
  | .vec _ | .cells _ | .fields .. =>
    let t := write s s.fresh v
    store {t with fresh := s.fresh+1} x (.ref s.fresh)
  | _ => store s x v

theorem read_after_write (s : S) (a : Nat) (v : V) :
    resolve (write s a v) (.ref a) = v := by
  simp [resolve, write]

def stop (s : S) (e : String) : S := {s with done := some (.error e)}

def enter (params : List String) (args : List V) : S :=
  if params.length != args.length then stop {} "TypeError" else
  let t := (params.zip args).foldl (fun s (x,v) => bindVar s x v) {}
  {t with inputs := params.map (fun x => (t.env.lookup x).getD .nil)}

def routine (params : List String) (f : (List V → S) → C) : Fn :=
  ⟨enter params, f, id, stop {} "!recursion"⟩

def lit (v : V) : E := fun _ => .ok v
def varE (x : String) : E := fun s =>
  match s.env.lookup x with
  | some v => .ok v
  | none => .error "UnboundLocalError"

def readE (e : E) (s : S) : R := (e s).map (resolve s)

def op (name : String) (x y : E) : E := fun s => do
  binary name (← readE x s) (← readE y s)

def cond (p y n : E) : E := fun s => do
  if truth (← readE p s) then y s else n s

def call (name : String) (xs : List E) : E := fun s => do
  intrinsic name (← xs.mapM (readE · s))

def result (s : S) : R := (s.done.getD (.ok .nil)).map (resolve s)

def invoke (f : List V → S) (xs : List E) : E := fun s => do
  let args ← xs.mapM (readE · s)
  if args.any (fun x => ["list","dict","object"].contains (kind x)) then throw "!mutable call"
  result (f args)

def readOnly (f : List V → S) (xs : List E) : E := fun s => do
  result (f (← xs.mapM (readE · s)))

theorem linked (dep : Fn) (caller : (List V → S) → Fn) (fuel depth : Nat) :
    source (caller (source dep fuel)) depth = target (caller (target dep fuel)) depth := by
  rw [link dep fuel, link]

def comprehension (mode x : String) (items value : E) : E := fun s => do
  let .vec xs ← readE items s | throw "!iterable"
  let item := fun v => readE value (store s x (.i v))
  match mode with
  | "all" => return .b (← xs.allM (fun v => do return truth (← item v)))
  | "any" => return .b (← xs.anyM (fun v => do return truth (← item v)))
  | "sum" => xs.foldlM (fun acc v => do binary "Add" acc (← item v)) (.i 0)
  | _ => return .vec (← xs.mapM (fun v => do asInt (← item v)))

/-- A tuple evaluates all elements before starting a lazy generator. -/
def tupleFold (mode x : String) (items : List E) (value : E) : E := fun s => do
  let xs ← items.mapM (readE · s)
  let item := fun v => readE value (store s x v)
  match mode with
  | "all" => return .b (← xs.allM (fun v => do return truth (← item v)))
  | "any" => return .b (← xs.anyM (fun v => do return truth (← item v)))
  | "sum" => xs.foldlM (fun acc v => do binary "Add" acc (← item v)) (.i 0)
  | _ => return .vec (← xs.mapM (fun v => do asInt (← item v)))

def active (s : S) := s.done.isNone
def step (f : S → S) : C := .step fun s => if active s then f s else s
def seq (xs : List C) := xs.foldr Cmd.seq (.step id)
def ret (e : E) : C := step fun s => {s with done := some (e s)}
def fail (name : String) : C := step fun s => stop s name

def assign (keys : List String) (es : List E) : C := step fun s =>
  match es.mapM (fun e => e s) with
  | .error e => stop s e
  | .ok vs => (keys.zip vs).foldl (fun t (k,v) => bindVar t k v) s

def change (x : V) (key : Option V) (v : V) (pop : Bool) : R := do
  match x, key with
  | .vec xs, none => return .vec (xs ++ [← asInt v])
  | .vec xs, some k =>
    let j ← indexOf xs (← asInt k)
    if pop then return .vec (xs.eraseIdx j)
    return .vec (xs.set j (← asInt v))
  | .fields obj xs, some k =>
    let name ← keyOf k
    return .fields obj ((name,← asInt v) :: xs.filter (fun p => p.1 != name))
  | _,_ => throw "!write"

def mutate (obj : E) (key : Option E) (val : E) (pop : Bool) : C := step fun s =>
  let update : Except String (Nat × V) := do
    let v ← readE val s
    let .ref a ← obj s | throw "!reference"
    let k ← key.mapM (readE · s)
    return (a, ← change (resolve s (.ref a)) k v pop)
  match update with
  | .error e => stop s e
  | .ok (a,v) => write s a v

def branch (p : E) (y n : C) : C :=
  .branch active
    (.seq (step fun s => match readE p s with
       | .ok b => store s "$cond" (.b (truth b))
       | .error e => stop s e)
      (.branch (fun s => active s && s.env.lookup "$cond" == some (.b true)) y n))
    (.step id)

def loop (limit : Nat) (flag : String) (p : E) (body : C) : C :=
  let still := fun s => active s && s.env.lookup flag == some (.b true)
  let check := fun c => Cmd.branch still (branch p c (assign [flag] [lit (.b false)])) (.step id)
  seq [assign [flag] [lit (.b true)], .rep limit (check body), check (fail "!iteration")]

def each (limit : Nat) (tag x : String) (items : E) (body : C) : C :=
  let i := tag ++ "index"
  let a := tag ++ "items"
  seq [assign [i,a] [lit (.i 0),items],loop limit tag
       (op "Lt" (varE i) (call "len" [varE a]))
       (seq [assign [x] [call "item" [varE a,varE i]],body,
             assign [i] [op "Add" (varE i) (lit (.i 1))]])]

def showV : V → String
  | .i n => "i" ++ toString n
  | .b b => if b then "true" else "false"
  | .f x => "f" ++ toString x.toBits.toNat
  | .vec xs => "[" ++ String.intercalate "," (xs.map toString) ++ "]"
  | .nil => "none"
  | .fields _ xs => "{" ++ String.intercalate "," ((xs.map fun (k,v) => k ++ "=" ++ toString v).mergeSort) ++ "}"
  | _ => "!unobserved"

def display (s : S) : String :=
  let answer := match result s with
    | .error e => "error " ++ e
    | .ok v => showV v
  String.intercalate "|" (answer :: s.inputs.map (showV ∘ resolve s))

end PyLean.Py
