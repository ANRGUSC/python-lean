import PyLean.Streaming

namespace PyLean.Py
open Machine

/-- Select a single handler on the original outcome. New exceptions escape. -/
def handles (tags : List String) (s : S) : Bool :=
  match s.done with
  | some (.error e) => e.toList.head? != some '!' && (tags.contains e || tags.contains "Exception")
  | _ => false

def dispatch : List (List String × C) → C → C
  | [], other => .branch active other (.step id)
  | (tags,h) :: hs, other =>
    .branch (handles tags) (.seq (.step (fun s => {s with done := none})) h) (dispatch hs other)

/-- Independent outcome rule via first matching index. -/
def handleResult (hs : List (List String × C)) (other : C) (s : S) : S :=
  match hs.find? (fun x => handles x.1 s) with
  | some (_,h) => eval h {s with done := none}
  | none => if active s then eval other s else s

theorem dispatch_exact (hs : List (List String × C)) (other : C) (s : S) :
    eval (dispatch hs other) s = handleResult hs other s := by
  induction hs with
  | nil => simp [dispatch, eval, handleResult]
  | cons a hs ih =>
    rcases a with ⟨tags,h⟩
    cases test : handles tags s <;> simp [dispatch, eval, test, ih, handleResult]

def lazyBool (isAnd : Bool) (x y : E) : E := fun s => do
  let v ← x s
  if truth (resolve s v) == isAnd then y s else return v

theorem short_circuit (s : S) (x y : E) (v : V) (b : Bool)
    (hx : x s = .ok v) (skip : truth (resolve s v) ≠ b) :
    lazyBool b x y s = .ok v := by
  simp [lazyBool, hx, skip, bind, Except.bind, pure, Except.pure]

def packageCall (op : String) (xs : List E) : E := fun s => do
  let args ← xs.mapM (readE · s)
  match op,args with
  | "removeprefix",[.str x,.str p] =>
      return .str (if x.startsWith p then (x.drop p.length).toString else x)
  | "removesuffix",[.str x,.str p] =>
      return .str (if x.endsWith p then (x.dropEnd p.length).toString else x)
  | "replace",[.str x,.str p,.str t] =>
      if p.isEmpty then
        return .str (t ++ String.join (x.toList.map (fun c => String.singleton c ++ t)))
      return .str (x.replace p t)
  | "isascii",[.str x] => return .b (x.toList.all (fun c => decide (c.toNat < 128)))
  | "get",[d,k] => extra "get" [d,k,.nil]
  | "prefixes",.str x :: ps | "suffixes",.str x :: ps =>
      return .b (← ps.anyM (fun p => do
        let .str t := p | throw "TypeError"
        return if op == "prefixes" then x.startsWith t else x.endsWith t))
  | _,_ => throw "!package domain"

end PyLean.Py
