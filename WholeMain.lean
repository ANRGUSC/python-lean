import PyLean.WholeModel

open Lean PyLean.Heft PyLean.Heft.Whole

structure Request where
  tasks : List Nat
  nodes : List Nat
  allowed : Array (Array Bool)
  duration : Array (Array Nat)
  parents : Array (List Nat)
  delay : Array (Array (Array (Array Nat)))
  weight : Array Nat
  comm : Array (Array Nat)
  now : Nat
  patched : Bool
  deriving FromJson

structure Response where
  order : List Nat
  schedule : List Timeline
  failed : Bool
  offender : Option Nat
  deriving ToJson

def Request.graph (r : Request) : Graph where
  tasks := r.tasks
  nodes := r.nodes
  allowed x p := r.allowed[x]![p]!
  duration x p := r.duration[x]![p]!
  parents x := r.parents[x]!
  delay u v p q := r.delay[u]![v]![p]![q]!
  weight x := r.weight[x]!
  comm u v := r.comm[u]![v]!
  now := r.now

/-- Adapter input indices are zero-based. Reject missing records and malformed
    DAGs before the executable model is called. -/
def validate (r : Request) : Except String Unit := do
  unless r.nodes.Nodup && r.tasks.Nodup && !r.nodes.isEmpty do
    throw "invalid task or processor identifiers"
  let mut seen := []
  for x in r.tasks do
    unless x < r.parents.size && x < r.weight.size && x < r.allowed.size &&
        x < r.duration.size && r.weight[x]! > 0 do throw "missing task record"
    for p in r.nodes do
      unless p < r.duration[x]!.size && p < r.allowed[x]!.size &&
          r.duration[x]![p]! > 0 do throw "missing or invalid duration or eligibility"
    for a in r.parents[x]! do
      unless seen.contains a && a < r.comm.size && x < r.comm[a]!.size &&
          a < r.delay.size && x < r.delay[a]!.size do throw "invalid graph or missing edge"
      for p in r.nodes do
        for q in r.nodes do
          unless p < r.delay[a]![x]!.size && q < r.delay[a]![x]![p]!.size do
            throw "missing transfer time"
    seen := x :: seen

def process (line : String) : Except String String := do
  let r : Request ← fromJson? (← Json.parse line)
  validate r
  let g := r.graph
  let out := execute (if r.patched then Patched.decideTask else run) g []
  let result : Response := ⟨order g, timelines g out.ledger, out.failed, out.offender⟩
  return (toJson result).compress

def main : IO Unit := do
  let input ← IO.getStdin
  let output ← IO.getStdout
  repeat
    let line ← input.getLine
    if line.isEmpty then break
    match process line with
    | .ok s => output.putStrLn s; output.flush
    | .error e => throw (IO.userError e)
