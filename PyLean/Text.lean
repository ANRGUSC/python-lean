import PyLean.Runtime

/-!
A syntax-directed specification for exact Python integers with positional arguments,
short-circuiting guards, and exceptional results. The source evaluator has no dependency
on the executable command language or its values, heap, primitive dispatch, or control.
-/
namespace PyLean.Text

inductive Bin where
  | plus | minus | times | floorDiv | modulo

inductive Test where
  | negative | nonzero

inductive Term where
  | number (n : Nat)
  | name (x : String)
  | neg (a : Term)
  | binary (op : Bin) (a b : Term)
  | choose (test : Test) (arg yes no : Term)
  | valueError

structure Definition where
  name : String
  params : List String
  body : Term

abbrev Env := List (String × Int)
abbrev Answer := Except String Int

def compute (op : Bin) (x y : Int) : Answer :=
  match op with
  | .plus => .ok (x+y)
  | .minus => .ok (x-y)
  | .times => .ok (x*y)
  | .floorDiv => if y = 0 then .error "ZeroDivisionError" else .ok (x.fdiv y)
  | .modulo => if y = 0 then .error "ZeroDivisionError" else .ok (x.fmod y)

def holds (c : Test) (x : Int) : Bool :=
  match c with
  | .negative => decide (x < 0)
  | .nonzero => decide (x ≠ 0)

def eval (ρ : Env) : Term → Answer
  | .number n => .ok n
  | .name x =>
    match ρ.lookup x with
    | some v => .ok v
    | none => .error "UnboundLocalError"
  | .neg a => do return -(← eval ρ a)
  | .binary op a b => do compute op (← eval ρ a) (← eval ρ b)
  | .choose c a yes no => do
    if holds c (← eval ρ a) then eval ρ yes else eval ρ no
  | .valueError => .error "ValueError"

def observe (d : Definition) (args : List Int) : Answer :=
  if args.length = d.params.length then eval (d.params.zip args) d.body
  else .error "TypeError"

/- Compilation into the shared Python--Lean runtime. -/
def embed : Answer → Py.R
  | .ok i => .ok (.i i)
  | .error e => .error e

def frame (ρ : Env) : Py.S :=
  {env := ρ.map fun pair => (pair.1, .i pair.2)}

def opcode : Bin → String
  | .plus => "Add"
  | .minus => "Sub"
  | .times => "Mult"
  | .floorDiv => "FloorDiv"
  | .modulo => "Mod"

def testCode : Test → Py.E → Py.E
  | .negative, e => Py.op "Lt" e (Py.lit (.i 0))
  | .nonzero, e => e

def lower : Term → Py.E
  | .number n => Py.lit (.i n)
  | .name x => Py.varE x
  | .neg a => Py.call "neg" [lower a]
  | .binary op a b => Py.op (opcode op) (lower a) (lower b)
  | .choose c a yes no => Py.cond (testCode c (lower a)) (lower yes) (lower no)
  | .valueError => fun _ => .error "ValueError"

def executable (d : Definition) : List Int → Py.R :=
  let run := Machine.compile (Py.ret (lower d.body)) id
  fun args =>
    if args.length != d.params.length then .error "TypeError"
    else Py.result (run (frame (d.params.zip args)))


private theorem checkedOpcode (op : Bin) (a b : Int) :
    Py.binary (opcode op) (.i a) (.i b) = embed (compute op a b) := by
  cases op <;> try rfl
  all_goals
    by_cases h : b = 0
    · subst b; rfl
    · simp [compute, opcode, Py.binary, Py.intOp, Py.kind, Py.asInt, h, embed, Bind.bind, Except.bind] <;> rfl

private theorem checkedName (ρ : Env) (x : String) :
    Py.varE x (frame ρ) = embed (eval ρ (.name x)) := by
  induction ρ with
  | nil => rfl
  | cons p ps ih =>
    rcases p with ⟨y,v⟩
    by_cases h : x = y
    · subst x; simp [frame, Py.varE, eval, embed]
    · simpa [frame, Py.varE, eval, List.lookup, show (x == y) = false from beq_eq_false_iff_ne.mpr h] using ih

private theorem readEmbed (e : Py.E) (s : Py.S) (r : Answer) (h : e s = embed r) :
    Py.readE e s = embed r := by
  rw [Py.readE, h]; cases r <;> rfl

private def testAnswer (c : Test) (y n : Py.E) (s : Py.S) : Answer → Py.R
  | .ok i => if holds c i then y s else n s
  | .error er => .error er

private theorem checkedTest (c : Test) (e y n : Py.E) (s : Py.S) (r : Answer)
    (h : e s = embed r) :
    Py.cond (testCode c e) y n s =
    testAnswer c y n s r := by
  have hd := readEmbed _ _ _ h
  have lt (i : Int) (hi : Py.readE e s = .ok (.i i)) :
      Py.readE (testCode .negative e) s = .ok (.b (decide (i < 0))) := by
    rw [testCode, Py.readE, Py.op]
    rw [hi]
    rfl
  cases r with
  | error er =>
    cases c <;> simp only [testCode, Py.cond, Py.readE, Py.op, h, embed] <;> rfl
  | ok i =>
    cases c with
    | negative => rw [Py.cond, lt _ hd]; rfl
    | nonzero =>
      rw [Py.cond, testCode, hd]
      change (if (i != 0) then y s else n s) = _
      simp [holds, testAnswer]

theorem expression_sound (ρ : Env) (t : Term) : lower t (frame ρ) = embed (eval ρ t) := by
  induction t with
  | number | valueError => rfl
  | name x => exact checkedName ρ x
  | neg a ha =>
    rw [lower, Py.call, eval]
    simp only [List.mapM_cons, List.mapM_nil, readEmbed _ _ _ ha]
    cases eval ρ a <;> rfl
  | binary op a b ha hb =>
    rw [lower, Py.op, readEmbed _ _ _ ha, readEmbed _ _ _ hb, eval]
    cases eval ρ a <;> cases eval ρ b <;> try rfl
    exact checkedOpcode _ _ _
  | choose c a y n ha hy hn =>
    rw [lower, checkedTest _ _ _ _ _ _ ha, eval]
    cases eval ρ a with
    | error => rfl
    | ok i => cases h : holds c i <;> simp [Bind.bind, Except.bind, testAnswer, h, hy, hn]

theorem sound (d : Definition) (args : List Int) :
    executable d args = embed (observe d args) := by
  unfold executable observe
  by_cases h : args.length = d.params.length
  · simp only [h, bne_self_eq_false, ite_false, ite_true, Bool.false_eq_true,
      Machine.correctness, id]
    let ρ := d.params.zip args
    change ((lower d.body (frame ρ)).map (Py.resolve (frame ρ))) = _
    rw [expression_sound]
    change _ = embed (eval ρ d.body)
    cases eval ρ d.body <;> rfl
  · simp [h, embed]

end PyLean.Text

