import PyLean.Residual

namespace PyLean.Py

def Cell.unpack : Cell → V
  | .nil => .nil
  | .ref a => .ref a
  | .i n => .i n
  | .str s => .str s
  | .b flag => .b flag
  | .f value => .f value

def toCell : V → Except String Cell
  | .i n => .ok (.i n)
  | .f f => .ok (.f f)
  | .str s => .ok (.str s)
  | .nil => .ok .nil
  | .b b => .ok (.b b)
  | .ref a => .ok (.ref a)
  | _ => .error "!nested temporary"

def compact (xs : List Cell) : V :=
  match xs.mapM (fun c => match c with | .i n => some n | _ => none) with
  | some ns => .vec ns
  | none => .cells xs

def gather (es : List E) : E := fun s => do
  let cells ← es.mapM (fun e => do toCell (← e s))
  return compact cells

def collectE (fresh : Bool) (x : String) (items pred value : E) : E := fun s => do
  let vs ← match ← readE items s with
    | .vec xs => pure (xs.map V.i)
    | .str t => pure (t.toList.map (fun c => V.str (String.singleton c)))
    | .cells ys => pure (ys.map Cell.unpack)
    | _ => throw "!iterable"
  let results ← vs.mapM (fun v => do
    let t := store s x v
    if truth (← readE pred t) then return some (← value t)
    return none)
  let ys := results.filterMap id
  if fresh then
    let rows ← ys.mapM (fun v => do
      let .vec row := v | throw "!row"
      return row)
    return .rows rows
  return compact (← ys.mapM toCell)

def lookupE (obj index : E) : E := fun s => do
  let v ← readE obj s
  let i ← readE index s
  match v with
  | .cells cells =>
    let k ← indexOf (List.replicate cells.length 0) (← asInt i)
    let some c := cells[k]? | throw "!index"
    return c.unpack
  | _ => extra "item" [v,i]

def sizeE (obj : E) : E := fun s => do
  match ← readE obj s with
  | .cells cells => return .i cells.length
  | .rows rows => return .i rows.length
  | x => extra "len" [x]

def editCells (obj : E) (key : Option E) (v : E) : C := step fun s =>
  let update : Except String (Nat × V) := do
    let val ← v s
    let .ref a ← obj s | throw "!reference"
    let k ← key.mapM (readE · s)
    let previous := resolve s (.ref a)
    let cells ← match previous with
      | .vec xs => pure (xs.map Cell.i)
      | .cells cs => pure cs
      | .fields .. => return (a, ← change previous k (resolve s val) false)
      | _ => throw "!write"
    let c ← toCell val
    match k with
    | none => return (a,compact (cells ++ [c]))
    | some i =>
      let j ← indexOf (List.replicate cells.length 0) (← asInt i)
      return (a, compact (cells.set j c))
  match update with
  | .error e => stop s e
  | .ok (a,v) => write s a v

def render (s : S) : Nat → V → String
  | 0, _ => "!observation depth"
  | n+1, .cells cs =>
    "m[" ++ String.intercalate "," (cs.map fun c => render s n (resolve s c.unpack)) ++ "]"
  | _+1, v => encode v

def displayCells (s : S) : String :=
  let answer := match result s with
    | .error e => "error " ++ e
    | .ok v => render s 8 v
  String.intercalate "|" (answer :: s.inputs.map (render s 8 ∘ resolve s))

theorem cell_roundtrip (c : Cell) : toCell c.unpack = .ok c := by
  cases c <;> rfl

/-- A fresh two-row comprehension allocates two independent list objects. -/
theorem separate_rows (x y z : Int) :
    let s := bindVar {} "m" (.rows [[x],[y]])
    let t := write s 0 (.vec [z])
    resolve t (.ref 0) = .vec [z] ∧ resolve t (.ref 1) = .vec [y] ∧
    resolve t (.ref 2) = .cells [.ref 0,.ref 1] := by
  exact ⟨rfl,rfl,rfl⟩

theorem shared_rows (x y : Int) :
    let s := bindVar {} "x" (.vec [x])
    let t := bindVar s "m" (.cells [.ref 0,.ref 0])
    let u := write t 0 (.vec [y])
    resolve u (.ref 1) = .cells [.ref 0,.ref 0] ∧
      resolve u (.ref 0) = .vec [y] := by
  exact ⟨rfl,rfl⟩


/-- A materialized list uses the same compensated update as the generator.
References inside a sum are outside this arithmetic fragment. -/
def listSum (arg : E) : E := fun s => do
  let v ← readE arg s
  match v with
  | .cells xs =>
    let add (total : V × Float) (item : Cell) := match item with
      | .ref _ => (.error "!nested sum" : Except String (V × Float))
      | _ => compensated total item.unpack
    let (a,c) ← xs.foldlM add (.i 0,0)
    if let .f t := a then
      if c != 0 && c.isFinite then return .f (t+c)
    return a
  | _ => intrinsic "sum" [v]

theorem vector_sum_unchanged (arg : E) (s : S) (xs : List Int)
    (h : readE arg s = .ok (.vec xs)) :
    listSum arg s = call "sum" [arg] s := by
  unfold listSum call
  rw [List.mapM_cons, h]
  rfl

end PyLean.Py
