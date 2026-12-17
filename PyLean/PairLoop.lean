import PyLean.FoldText

namespace PyLean.Text.PairLoop

deriving instance DecidableEq for Bin, Test, Term, Definition

structure Program where
  left : Definition
  right : Definition
  deriving DecidableEq

abbrev State := Int × Int
abbrev Output := Except String State

def assign (lhs line : String) (args : List String) : Option Term := do
  let text := chars (← indent 8 line)
  let key := chars (lhs ++ " = ")
  guard (text.take key.length == key)
  ret args ("return " ++ String.ofList (text.drop key.length))

/-- Two sequential updates over a closed integer interval. -/
def parsePair (src : List String) : Option Program := do
  guard (src.all fun line => line.toByteArray.data.toList.all fun b => b.toNat < 128 && b.toNat != 10)
  let head :: tail := src | none
  let ["def",f,"(",n,")",":"] ← tokens (← indent 0 head) | none
  let lines ← match tail with
    | l :: ls =>
      if (chars l).take 7 == chars "    \"\"\"" then
        doc (String.ofList ((chars l).drop 7) :: ls)
      else some tail
    | _ => none
  let [a,b,c,d,e,h,k] := lines | none
  guard (a == "    if " ++ n ++ " < 0:" && b == "        raise ValueError")
  let raw := chars (← indent 4 c)
  let x := String.ofList (raw.takeWhile nameChar)
  let y := String.ofList (((raw.dropWhile nameChar).drop 3).takeWhile nameChar)
  guard (raw == chars (x ++ " = " ++ y ++ " = 1"))
  guard (d == "    for i in range(" ++ n ++ " + 1):" && k == "    return " ++ x)
  let args := [x,y,"i"]
  guard ([n,x,y,"i",f].all (fun z => ident z && z != "range") &&
    n != x && n != y && n != "i" && x != y && x != "i" && y != "i")
  return ⟨⟨f,args,← assign x e args⟩,⟨f,args,← assign y h args⟩⟩

def step (ev : Definition → List Int → Answer) (d : Program) (s : State) (i : Int) : Output := do
  let x ← ev d.left [s.1,s.2,i]
  let y ← ev d.right [x,s.2,i]
  return (x,y)

def refState (d : Program) (n : Nat) : Output :=
  (List.range' 0 n).foldlM (fun s (i : Nat) => step observe d s i) (1,1)

def reference (d : Program) (n : Int) : Answer :=
  if n < 0 then .error "ValueError" else (refState d (n.toNat+1)).map Prod.fst

def target (d : Program) (n : Int) : Answer :=
  if n < 0 then .error "ValueError" else
    (Py.stream (step (fun t args => Fold.unbox (executable t args)) d) 1
      (n.toNat+1) 0 (1,1)).map Prod.fst

theorem simulated (d : Program) (k i : Nat) (s : State) :
    Py.stream (step observe d) 1 k i s =
      (List.range' i k).foldlM (fun z (j : Nat) => step observe d z j) s := by
  induction k generalizing i s with
  | zero => rfl
  | succ k ih =>
    rw [Py.stream, List.range'_succ, List.foldlM_cons]
    cases step observe d s i with
    | error => rfl
    | ok z => simpa [bind,Except.bind] using ih (i+1) z

theorem preserves (d : Program) (n : Int) : target d n = reference d n := by
  have h : (fun t args => Fold.unbox (executable t args)) = observe := by
    funext t args
    exact Fold.unbox_sound t args
  unfold target reference refState
  rw [h]
  have e := simulated d (n.toNat+1) 0 (1,1)
  simp only [Int.natCast_zero] at e
  rw [e]

theorem next (d : Program) (n : Nat) (s : State) (h : refState d n = .ok s) :
    refState d (n+1) = step observe d s n := by
  unfold refState at *
  rw [List.range'_concat,List.foldlM_append,h]
  simp
  rfl

def semantics (src : List String) (n : Int) := (parsePair src).map (reference · n)

theorem accepted {src : List String} {d : Program} (h : parsePair src = some d) (n : Int) :
    semantics src n = some (target d n) := by simp [semantics,h,preserves]

end PyLean.Text.PairLoop
