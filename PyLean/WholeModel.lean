import PyLean.Patched

/- A functional model of the complete scheduling loop. Inputs provide normalized
   times and graph data, never choices, start times, ranks or the HEFT order. -/
namespace PyLean.Heft.Whole

structure Graph where
  tasks : List Nat                    -- topological order
  nodes : List Nat                    -- network iteration order
  allowed : Nat → Nat → Bool
  duration : Nat → Nat → Nat
  parents : Nat → List Nat
  delay : Nat → Nat → Nat → Nat → Nat -- parent, child, source node, destination
  weight : Nat → Nat                  -- average runtime, in scaled rank units
  comm : Nat → Nat → Nat              -- average edge time, same scale
  now : Nat

/-- The reverse-topological rank table. Each edge uses the successor rank
    plus that edge's mean communication cost, with a zero base for leaves. -/
def scores (g : Graph) : List Nat → Nat → Nat
  | [] => fun _ => 0
  | x :: xs =>
    let rest := scores g xs
    let offers := xs.map fun y =>
      if x ∈ g.parents y then rest y + g.comm x y else 0
    let v := g.weight x + offers.foldr max 0
    fun t => if t = x then v else rest t

def order (g : Graph) : List Nat :=
  let rank := scores g g.tasks
  g.tasks.mergeSort (fun a b => decide (rank b ≤ rank a))

structure Job where
  name : Nat
  pick : Choice
  deriving Repr, DecidableEq

abbrev Ledger := List Job

def Job.interval (j : Job) : Interval := ⟨j.name, j.pick.start, j.pick.stop⟩

/-- Ledger entries are newest first. The chronological calendar is obtained
    by ordered insertion, independently for each processor. -/
def calendar (p : Nat) : Ledger → List Interval
  | [] => []
  | j :: s =>
    let old := calendar p s
    if j.pick.node = p then insert j.interval old else old

def timelines (g : Graph) (s : Ledger) : List Timeline :=
  g.nodes.map fun p => ⟨p, calendar p s⟩

def lookup (s : Ledger) (a : Nat) : Choice :=
  match s.find? (fun j => j.name == a) with
  | some j => j.pick
  | none => ⟨0, 0, 0⟩  -- unreachable on any dependency under the graph theorem

def arrival (g : Graph) (s : Ledger) (x p a : Nat) : Transfer :=
  let old := lookup s a
  ⟨old.stop, g.delay a x old.node p⟩

def row (g : Graph) (s : Ledger) (x p : Nat) : Row :=
  ⟨p, g.allowed x p, g.duration x p, (g.parents x).map (arrival g s x p), calendar p s⟩

def view (g : Graph) (s : Ledger) (x : Nat) : Input :=
  ⟨g.now, false, g.nodes.map (row g s x)⟩

structure Result where
  ledger : Ledger
  failed : Bool
  offender : Option Nat
  deriving Repr

abbrev Select := Input → Observation

def loop (select : Select) (g : Graph) : List Nat → Ledger → Result
  | [], s => ⟨s, false, none⟩
  | x :: xs, s =>
    if x ∈ s.map Job.name then loop select g xs s
    else
      let o := select (view g s x)
      match o.choice with
      | none => ⟨s, true, o.offender⟩
      | some c => loop select g xs (⟨x,c⟩ :: s)

def execute (select : Select) (g : Graph) (s : Ledger := []) : Result :=
  loop select g (order g) s

/-- The substitution is unconditional, including failed and skipped tasks. -/
theorem original_preserves (g : Graph) (s : Ledger) :
    execute Python.decision g s = execute run g s := by
  rw [show Python.decision = run from funext decision_preserves]

theorem patched_preserves (g : Graph) (s : Ledger) :
    execute Patched.source g s = execute Patched.decideTask g s := by
  rw [show Patched.source = Patched.decideTask from funext Patched.equivalent]

end PyLean.Heft.Whole
