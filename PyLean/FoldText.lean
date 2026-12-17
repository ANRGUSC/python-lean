import PyLean.TextParse
import PyLean.Streaming

/- Exact-source scalar reductions. The reference folds the mathematical
range. The compiled loop streams through compiled expression programs.
The number of steps is obtained from the input, never an external budget. -/
namespace PyLean.Text.Fold

structure Loop where
  rejectNegative : Bool
  init : Definition
  step : Definition

private def body (fname n : String) (neg : Bool) (lines : List String) : Option Loop := do
  let [a,b,c,d] := lines | none
  let initLine := chars (← indent 4 a)
  let acc := String.ofList (initLine.takeWhile nameChar)
  guard (ident acc && acc != n && acc != "range")
  let ' ' :: '=' :: ' ' :: rest := initLine.dropWhile nameChar | none
  let init ← ret [n] ("return " ++ String.ofList rest)
  let ["for",i,"in","range","(","1",",",x,"+","1",")",":"] ← tokens (← indent 4 b) | none
  guard (ident i && i != n && i != acc && i != "range" && x == n)
  let update := chars (← indent 8 c)
  guard (String.ofList (update.takeWhile nameChar) == acc)
  let ' ' :: tail := update.dropWhile nameChar | none
  let (op,rhs) ← match tail with
    | '+' :: '=' :: ' ' :: xs => some (Bin.plus,xs)
    | '-' :: '=' :: ' ' :: xs => some (Bin.minus,xs)
    | '*' :: '=' :: ' ' :: xs => some (Bin.times,xs)
    | '/' :: '/' :: '=' :: ' ' :: xs => some (Bin.floorDiv,xs)
    | '%' :: '=' :: ' ' :: xs => some (Bin.modulo,xs)
    | _ => none
  let params := [n,acc,i]
  let e ← ret params ("return " ++ String.ofList rhs)
  let ["return",r] ← tokens (← indent 4 d) | none
  guard (r == acc)
  return ⟨neg,⟨fname,[n],init⟩,⟨fname,params,.binary op (.name acc) e⟩⟩

def parseLoop (src : String) : Option Loop := do
  guard (src.toByteArray.data.toList.all fun b => b.toNat < 128)
  let head :: tail := linesOf (chars src) [] | none
  let ["def",f,"(",n,":","int",")","->","int",":"] ← tokens (← indent 0 head) | none
  guard (ident f && ident n && f != "range" && n != "range")
  let lines ← match tail with
    | "    \"\"\"" :: ys => doc ys
    | _ => some tail
  match lines.filter (· != "") with
  | [a,b,c,d,e,f'] =>
    let ["if",x,"<","0",":"] ← tokens (← indent 4 a) | none
    guard (x == n)
    let .valueError ← raiseOrReturn [n] (← indent 8 b) | none
    body f n true [c,d,e,f']
  | xs => body f n false xs

def reference (d : Loop) (n : Int) : Answer := do
  if d.rejectNegative && n < 0 then throw "ValueError"
  let a ← observe d.init [n]
  (List.range' 1 n.toNat).foldlM (fun z (i : Nat) => observe d.step [n,z,i]) a

def unbox : Py.R → Answer
  | .ok (.i x) => .ok x
  | .error e => .error e
  | _ => .error "!non-integer"

def compiled (d : Loop) (n : Int) : Answer := do
  if d.rejectNegative && n < 0 then throw "ValueError"
  let a ← unbox (executable d.init [n])
  Py.stream (fun z i => unbox (executable d.step [n,z,i])) 1 n.toNat 1 a

theorem unbox_sound (d : Definition) (xs : List Int) :
    unbox (executable d xs) = observe d xs := by
  rw [sound]
  cases observe d xs <;> rfl

theorem loop_simulation (step : Definition) (n : Int) (k i : Nat) (a : Int) :
    Py.stream (fun z j => unbox (executable step [n,z,j])) 1 k i a =
      (List.range' i k).foldlM (fun z (j : Nat) => observe step [n,z,j]) a := by
  induction k generalizing i a with
  | zero => rfl
  | succ k ih =>
    rw [Py.stream, List.range'_succ, List.foldlM_cons, unbox_sound]
    cases observe step [n,a,i] with
    | error => rfl
    | ok z => simpa using! ih (i+1) z

theorem preserves (d : Loop) (n : Int) : compiled d n = reference d n := by
  unfold reference compiled
  rw [unbox_sound]
  by_cases h : (d.rejectNegative && decide (n < 0)) = true
  · simp [h]; rfl
  · simp only [h, Bool.false_eq_true, ite_false]
    cases observe d.init [n] with
    | error => rfl
    | ok z => exact loop_simulation d.step n n.toNat 1 z

def semantics (src : String) (n : Int) := (parseLoop src).map (reference · n)
def translate (src : String) := (parseLoop src).map compiled

theorem source_to_target (src : String) (n : Int) :
    (translate src).map (· n) = semantics src n := by
  unfold translate semantics
  cases parseLoop src <;> simp [preserves]

theorem accepted {src : String} {d : Loop} (p : parseLoop src = some d) (n : Int) :
    semantics src n = some (compiled d n) := by
  rw [semantics,p,Option.map_some,← preserves]

/-- A prefix invariant proves both the output and absence of intermediate exceptions. -/
theorem invariant (d : Loop) (n : Nat) (inv : Nat → Int)
    (seed : observe d.init [n] = .ok (inv 0))
    (step : ∀ k : Nat, k < n → observe d.step [n,inv k,↑k+1] = .ok (inv (k+1))) :
    reference d n = .ok (inv n) := by
  let f := fun z (j : Nat) => observe d.step [n,z,j]
  have pre (k : Nat) (hk : k ≤ n) :
      (List.range' 1 k).foldlM f (inv 0) = .ok (inv k) := by
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [List.range'_concat, List.foldlM_append, ih (by omega)]
      change [1 + 1*k].foldlM f (inv k) = _
      have h : f (inv k) (1 + 1*k) = .ok (inv (k+1)) := by
        simpa [f, Int.add_comm] using step k hk
      rw [List.foldlM_cons, h]
      rfl
  have h : (d.rejectNegative && decide ((n : Int) < 0)) = false := by simp
  unfold reference
  rw [seed, h, Int.toNat_natCast]
  exact pre n (Nat.le_refl n)

theorem negative (d : Loop) (guarded : d.rejectNegative = true) (n : Int) (h : n < 0) :
    reference d n = .error "ValueError" := by
  simp [reference, guarded, h]
  rfl

def factorial : Nat → Int
  | 0 => 1
  | n+1 => factorial n * (↑n+1)

theorem positive (n : Nat) : 0 < factorial n := by
  induction n with
  | zero => decide
  | succ k ih =>
    rw [factorial]
    exact Int.mul_pos ih (by omega)

def triangle : Nat → Int
  | 0 => 0
  | n+1 => triangle n + (↑n+1)

theorem triangle_formula (n : Nat) : 2 * triangle n = (n : Int) * (n+1) := by
  induction n with
  | zero => rfl
  | succ k ih => rw [triangle, Int.natCast_succ]; grind

end PyLean.Text.Fold
