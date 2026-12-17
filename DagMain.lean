import PyLean.DagPolicy

open Lean PyLean.Heft PyLean.Heft.Whole

/-- Only topological order, processor order, and primitive integer data. -/
structure DispatchInput where
  tasks : List Nat
  nodes : List Nat
  allowed : Array (Array Bool)
  duration : Array (Array Nat)
  parents : Array (List Nat)
  delay : Array (Array (Array (Array Nat)))
  now : Nat
  policy : String
  deriving FromJson

def DispatchInput.graph (r : DispatchInput) : Graph where
  tasks := r.tasks
  nodes := r.nodes
  allowed x p := r.allowed[x]![p]!
  duration x p := r.duration[x]![p]!
  parents x := r.parents[x]!
  delay u v p q := r.delay[u]![v]![p]![q]!
  weight _ := 0 -- none of these algorithms uses upward ranks
  comm _ _ := 0
  now := r.now

structure DispatchOutput where
  exception : Option String
  schedule : List Timeline
  deriving ToJson

def processDispatch (line : String) : Except String String := do
  let r : DispatchInput ← fromJson? (← Json.parse line)
  let k : Dispatch.Policy ← match r.policy with
  | "available" => pure .available
  | "execution" => pure .execution
  | "completion" => pure .completion
  | "start" => pure .start
  | "fastest" => pure .fastest
  | _ => throw "unknown dispatch policy"
  unless r.tasks.Nodup && r.nodes.Nodup && !r.nodes.isEmpty do throw "invalid indices"
  let mut seen := []
  for t in r.tasks do
    unless t < r.parents.size && t < r.duration.size && t < r.allowed.size do
      throw "missing task"
    for p in r.nodes do
      unless p < r.allowed[t]!.size && p < r.duration[t]!.size && r.duration[t]![p]! > 0 do
        throw "missing processor or zero duration"
    for a in r.parents[t]! do
      unless seen.contains a && a < r.delay.size && t < r.delay[a]!.size do throw "invalid edge"
      for p in r.nodes do
        for q in r.nodes do
          unless p < r.delay[a]![t]!.size && q < r.delay[a]![t]![p]!.size do
            throw "missing transfer"
    seen := t :: seen
  let out := Dispatch.run Dispatch.reduce k r.graph
  let v : DispatchOutput := ⟨if out.failed then some "ConstraintViolation" else none,
                             timelines r.graph out.ledger⟩
  return (toJson v).compress

def main : IO Unit := do
  let input ← IO.getStdin
  let output ← IO.getStdout
  repeat
    let line ← input.getLine
    if line.isEmpty then break
    match processDispatch line with
    | .ok s => output.putStrLn s; output.flush
    | .error e => throw (IO.userError e)

