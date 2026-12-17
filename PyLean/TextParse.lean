import PyLean.Text

/- Parsing is part of the Lean specification. The theorem for each fixture reduces
the parser on its exact source string in the kernel, with no host AST premise. -/
namespace PyLean.Text
abbrev Tokens := List String

-- Read the actual byte sequence. No abstract UTF-8 decoder enters a reduction.
-- All callers of chars operate on ASCII, checked once at entry to parse.
private def chars (s : String) : List Char :=
  s.toByteArray.data.toList.map fun b => Char.ofNat b.toNat

private def linesOf : List Char → List Char → List String
  | [], acc => [String.ofList acc.reverse]
  | '\n' :: xs, acc => String.ofList acc.reverse :: linesOf xs []
  | c :: xs, acc => linesOf xs (c :: acc)

private def nameChar (c : Char) := c.isAlphanum || c == '_'

private def ident (x : String) : Bool :=
  ((chars x).head?.any Char.isAlpha) && (chars x).all nameChar &&
  !["False","None","True","and","as","assert","async","await","break","class","continue",
    "def","del","elif","else","except","finally","for","from","global","if","import","in",
    "is","lambda","nonlocal","not","or","pass","raise","return","try","while","with",
    "yield","ValueError","int","float"].contains x

private def lex : Nat → List Char → Option Tokens
  | 0, _ => none
  | _+1, [] => some []
  | k+1, ' ' :: xs => lex k xs
  | k+1, '-' :: '>' :: xs => (lex k xs).map ("->" :: ·)
  | k+1, '/' :: '/' :: xs => (lex k xs).map ("//" :: ·)
  | k+1, c :: xs => do
    if nameChar c then
      let w := String.ofList (c :: xs.takeWhile nameChar)
      return w :: (← lex k (xs.dropWhile nameChar))
    else
      guard ((chars "()+-*,%:<>").contains c)
      return String.ofList [c] :: (← lex k xs)

private def tokens (s : String) := lex ((chars s).length + 1) (chars s)

private def parameters : Tokens → Option (List String)
  | [x,":",ty,")","->","int",":"] => do
      guard (ident x && (ty == "int" || ty == "float"))
      return [x]
  | x :: ":" :: ty :: "," :: xs => do
      guard (ident x && (ty == "int" || ty == "float"))
      let tail ← parameters xs
      guard (!tail.contains x)
      return x :: tail
  | _ => none

private def bin : String → Option (Bin × Nat)
  | "+" => some (.plus, 1)
  | "-" => some (.minus, 1)
  | "*" => some (.times, 2)
  | "//" => some (.floorDiv, 2)
  | "%" => some (.modulo, 2)
  | _ => none

private def decimal (s : String) : Option Nat := do
  let digits := chars s
  guard (!digits.isEmpty && decide (digits.length ≤ 640) && digits.all Char.isDigit)
  guard (s == "0" || digits.head? != some '0')
  return digits.foldl (fun n c => n*10+(c.toNat - 48)) 0

mutual
  private def expr (names : List String) : Nat → Nat → Tokens → Option (Term × Tokens)
    | 0, _, _ => none
    | _+1, _, [] => none
    | k+1, floor, "(" :: xs => do
        let (t, ")" :: tail) ← expr names k 0 xs | none
        more names k floor t tail
    | k+1, floor, "-" :: xs => do
        let (t, tail) ← expr names k 3 xs
        more names k floor (.neg t) tail
    | k+1, floor, x :: xs => do
        if names.contains x then
          more names k floor (.name x) xs
        else
          more names k floor (.number (← decimal x)) xs
  private def more (names : List String) : Nat → Nat → Term → Tokens → Option (Term × Tokens)
    | 0, _, _, _ => none
    | _+1, _, a, [] => some (a, [])
    | k+1, floor, a, op :: xs => do
        let some (b,prec) := bin op | return (a, op :: xs)
        if prec < floor then return (a, op :: xs)
        let (rhs,tail) ← expr names k (prec+1) xs
        more names k floor (.binary b a rhs) tail
end

private def ret (args : List String) (line : String) : Option Term := do
  let "return" :: xs ← tokens line | none
  let fuel := 3*xs.length + 4
  let (t,tail) ← expr args fuel 0 xs
  if tail.isEmpty then return t
  let "if" :: ys := tail | none
  let (c,"else" :: zs) ← expr args fuel 0 ys | none
  let (e,[]) ← expr args fuel 0 zs | none
  return .choose .nonzero c t e

private def indent (n : Nat) (s : String) : Option String := do
  let blanks := (chars s).takeWhile (· == ' ')
  guard (blanks.length == n)
  return String.ofList ((chars s).drop n)

private def inLiteral (s : String) : Bool :=
  (chars s).all fun c => c != '"' && c != '\\' && c != '\x00' && c != '\r'

private def safeDoc : List Char → Bool
  | [] => true
  | '"' :: '"' :: _ => false
  | c :: xs => c != '\\' && c != '\x00' && c != '\r' && safeDoc xs

private def doc : List String → Option (List String)
  | [] => none
  | "    \"\"\"" :: xs => some xs
  | x :: xs => do guard (safeDoc (chars x)); doc xs

private def raiseOrReturn (args : List String) (line : String) : Option Term := do
  let opener := chars "raise ValueError(\""
  let text := chars line
  if text.take opener.length == opener then
    let rest := (text.drop opener.length).reverse
    guard (rest.take 2 == [')','"'])
    guard (inLiteral (String.ofList (rest.drop 2)))
    return .valueError
  ret args line

private def suite (args : List String) : List String → Option Term
  | [x] => do ret args (← indent 4 x)
  | [x,y,z] => do
    let ["if",id,"<","0",":"] ← tokens (← indent 4 x) | none
    guard (args.contains id)
    return .choose .negative (.name id) (← raiseOrReturn args (← indent 8 y))
      (← ret args (← indent 4 z))
  | _ => none

def parse (source : String) : Option Definition := do
  guard (source.toByteArray.data.toList.all fun b => b.toNat < 128)
  let head :: tail := linesOf (chars source) [] | none
  let "def" :: id :: "(" :: xs ← tokens (← indent 0 head) | none
  guard (ident id)
  let args ← parameters xs
  let lines ← match tail with
    | "    \"\"\"" :: ys => doc ys
    | _ => some tail
  return ⟨id,args,← suite args (lines.filter (· != ""))⟩

def semantics (src : String) (args : List Int) : Option Answer :=
  (parse src).map (observe · args)

def translate (src : String) : Option (List Int → Py.R) :=
  (parse src).map executable

theorem preserves (src : String) (args : List Int) :
    (translate src).map (· args) = (semantics src args).map embed := by
  unfold translate semantics
  cases parse src <;> simp [sound]

theorem accepted (src : String) (d : Definition) (h : parse src = some d) (args : List Int) :
    (semantics src args).map embed = some (executable d args) := by
  simp [semantics, h, sound]

end PyLean.Text

