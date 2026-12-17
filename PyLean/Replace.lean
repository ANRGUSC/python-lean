import Std

namespace PyLean.Replace

abbrev Rule := Char × List Char
abbrev Rules := List Rule

/-- Source performs each full pass, including replacements of earlier output. -/
def passOne (r : Rule) : List Char → List Char
  | [] => []
  | c :: cs => (if c = r.1 then r.2 else [c]) ++ passOne r cs

def reference (rs : Rules) (xs : List Char) := rs.foldl (fun s r => passOne r s) xs

theorem pass_append (r : Rule) (xs ys : List Char) :
    passOne r (xs ++ ys) = passOne r xs ++ passOne r ys := by
  induction xs <;> simp [passOne, *,List.append_assoc]

theorem ref_append (rs : Rules) (xs ys : List Char) :
    reference rs (xs ++ ys) = reference rs xs ++ reference rs ys := by
  induction rs generalizing xs ys with
  | nil => rfl
  | cons r rs ih =>
    change reference rs (passOne r (xs ++ ys)) = _
    rw [pass_append, ih]
    rfl

theorem ref_empty (rs : Rules) : reference rs [] = [] := by
  induction rs with
  | nil => rfl
  | cons r rs ih => exact ih

def table (rs : Rules) := rs.map fun r => (r.1, reference rs [r.1])

def lookup : Rules → Char → List Char
  | [], c => [c]
  | r :: rs, c => if c = r.1 then r.2 else lookup rs c

theorem entry (rs : Rules) (c : Char) (f : Char → List Char) :
    lookup (rs.map (fun r => (r.1, f r.1))) c =
    if c ∈ rs.map Prod.fst then f c else [c] := by
  induction rs with
  | nil => simp [lookup]
  | cons a rs ih =>
    by_cases eq : c = a.1
    · simp [lookup,eq]
    · simp only [List.map_cons, List.mem_cons, lookup, ite_false, ih, eq, false_or]

theorem identity {c : Char} {rs : Rules} (h : c ∉ rs.map Prod.fst) :
    reference rs [c] = [c] := by
  induction rs with
  | nil => rfl
  | cons a rs ih =>
    simp only [List.map_cons, List.mem_cons, not_or] at h
    change reference rs (passOne a [c]) = _
    simpa [passOne,h.1] using ih h.2

theorem symbol (rs : Rules) (c : Char) : lookup (table rs) c = reference rs [c] := by
  unfold table
  rw [entry rs c (fun z => reference rs [z])]
  split
  · rfl
  · exact (identity ‹_›).symm

def run (t : Rules) (xs : List Char) := xs.flatMap (lookup t)

theorem fusion (rs : Rules) (xs : List Char) :
    reference rs xs = run (table rs) xs := by
  induction xs with
  | nil => exact ref_empty rs
  | cons x xs ih =>
    have e := ref_append rs [x] xs
    rw [ih, ← symbol] at e
    exact e

def bans (t : Rules) (c : Char) : Bool :=
  (t.map Prod.fst).contains c && t.all (fun r => !r.2.contains c)

theorem excluded (t : Rules) (c : Char) (safe : bans t c = true) (xs : List Char) :
    c ∉ run t xs := by
  simp only [bans, Bool.and_eq_true, List.contains_iff_mem, List.all_eq_true,
    Bool.not_eq_true', Bool.eq_false_iff] at safe
  intro h
  obtain ⟨x,_,mem⟩ := List.mem_flatMap.mp h
  suffices go : ∀ rs : Rules, (x = c → c ∈ rs.map Prod.fst) →
      (∀ r ∈ rs, c ∉ r.2) → c ∉ lookup rs x from
    go t (fun _ => safe.1) (fun r hr hc => safe.2 r hr (List.contains_iff_mem.mpr hc)) mem
  intro rs
  induction rs with
  | nil => simp [lookup]; grind
  | cons r rs ih =>
    intro key free
    rw [lookup]
    split
    · exact free _ (by simp)
    · apply ih
      · intro e
        have tmp := key e
        simp only [List.map_cons, List.mem_cons] at tmp
        grind
      · exact fun a ha => free a (List.mem_cons_of_mem _ ha)

/-- A deliberately narrow concrete grammar. Reading the rule list back from
an untrusted frontend requires reproducing the entire function string. -/
def printable (c : Char) : Bool := decide (32 ≤ c.toNat ∧ c.toNat < 127) && c != '\\'

def validRule (r : Rule) := printable r.1 && r.2.all (fun c => printable c && c != '"')

def identifier (name : String) := name.startsWith "_" && name != "__debug__" &&
  name.toList.all (fun c => c.isAlphanum || c == '_')

def render (name : String) (rs : Rules) :=
  "def " ++ name ++ "(s: str, /) -> str:\n    return (\n        s" ++
  String.intercalate "\n        " (rs.map fun r =>
    ".replace(" ++ (if r.1 = '"' then "'\"'" else "\"" ++ String.singleton r.1 ++ "\"") ++
    ", \"" ++ String.ofList r.2 ++ "\")") ++ "\n    )\n"

def denotes (name text : String) (rs : Rules) (xs ys : List Char) : Prop :=
  identifier name = true ∧ rs.all validRule = true ∧ text = render name rs ∧ ys = reference rs xs

theorem validate (name text : String) (binding : identifier name = true) (rs t : Rules) (ok : rs.all validRule = true)
    (exactText : text = render name rs) (compiled : t = table rs) (xs : List Char) :
    denotes name text rs xs (run t xs) :=
  ⟨binding, ok, exactText, by rw [compiled, fusion]⟩

end PyLean.Replace
