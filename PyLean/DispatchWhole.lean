import PyLean.Whole
import PyLean.DagPolicy

namespace PyLean.Heft.Dispatch
open Whole

/-- Fastest filters first. For unfiltered scans we require unrestricted
placement. This is sufficient but need not be necessary on a given graph. -/
def Admissible (k : Policy) (g : Graph) :=
  k = .fastest ∨ ∀ x ∈ g.tasks, ∀ p ∈ g.nodes, g.allowed x p = true

/-- The local objective quantifies over processors and times independently of
which rows the executable policy examined or what it returned. -/
structure OptimalAppend (k : Policy) (g : Graph) (s : Ledger) (j : Job) : Prop where
  node : j.pick.node ∈ g.nodes
  duration : j.pick.stop = j.pick.start + g.duration j.name j.pick.node
  legal : AppendAt g.now (row g s j.name j.pick.node) j.pick.start
  best : ∀ p ∈ g.nodes, ∀ t, AppendAt g.now (row g s j.name p) t →
    score k g.now (row g s j.name j.pick.node) j.pick.start ≤
    score k g.now (row g s j.name p) t

inductive History (k : Policy) (g : Graph) : Ledger → Prop
  | empty : History k g []
  | step {s j} : History k g s → OptimalAppend k g s j → History k g (j :: s)

structure Finished (k : Policy) (g : Graph) (r : Result) : Prop where
  success : r.failed = false ∧ r.offender = none
  safe : Safe g r.ledger
  covers : ∀ x, x ∈ r.ledger.map Job.name ↔ x ∈ g.tasks
  history : History k g r.ledger

theorem append_feasible {now t : Nat} {p : Row} (h : AppendAt now p t) :
    Feasible now p t :=
  ⟨h.1,h.2.1,h.2.2.1,fun b hb => Or.inr (h.2.2.2 b hb)⟩

private theorem contains {k : Policy} {ps : List Row} {p : Row}
    (m : p ∈ ps) (a : p.allowed = true) : p ∈ candidates k ps := by
  unfold candidates
  split
  · exact List.mem_filter.mpr ⟨m,a⟩
  · exact m

private theorem subset {k : Policy} {ps : List Row} {p : Row}
    (m : p ∈ candidates k ps) : p ∈ ps := by
  unfold candidates at m
  split at m
  · exact (List.mem_filter.mp m).1
  · exact m

private theorem choose {k : Policy} {g : Graph} {s : Ledger} {x : Nat}
    (w : WellFormed g) (a : Admissible k g) (safe : Safe g s) (hx : x ∈ g.tasks) :
    ∃ c, (decide scan k (view g s x)).choice = some c ∧ OptimalAppend k g s ⟨x,c⟩ := by
  obtain ⟨p,hp,allowed⟩ := w.eligible x hx
  have present : row g s x p ∈ candidates k (view g s x).rows :=
    contains (List.mem_map_of_mem hp) allowed
  have valid : ∀ q ∈ candidates k (view g s x).rows, q.allowed = true ∧ Ordered 0 q.busy := by
    intro q hq
    obtain ⟨n,hn,rfl⟩ := List.mem_map.mp (subset hq)
    refine ⟨?_,safe.ordered n⟩
    rcases a with rfl | all
    · simp only [candidates, ite_true] at hq
      exact (List.mem_filter.mp hq).2
    · exact all _ hx _ hn
  obtain ⟨q,mem,sel,legal,low⟩ := minimum k g.now _ (List.ne_nil_of_mem present) valid
  obtain ⟨n,hn,rfl⟩ := List.mem_map.mp (subset mem)
  refine ⟨bid ready g.now (row g s x n),?_,hn,rfl,legal,?_⟩
  · unfold decide
    change (match scan k g.now (view g s x).rows with
      | .ok (some (v,c)) => if v.allowed then observe insert (view g s x).rows (.ok (some c))
          else observe insert (view g s x).rows (.error v.node)
      | _ => ⟨none,some "ConstraintViolation",none,snapshot (view g s x).rows⟩).choice = _
    rw [sel]
    simp only [legal.1, ite_true]
    rfl
  · intro b hb t ht
    exact low _ (contains (List.mem_map_of_mem hb) ht.1) t ht

/-- This induction is parametric in the policy. The proof consumes a
one-step contract and the common ledger invariant. -/
theorem compose {k : Policy} {g : Graph} (w : WellFormed g) (select : Select)
    (rule : ∀ s x, Safe g s → x ∈ g.tasks →
      ∃ c, (select (view g s x)).choice = some c ∧ OptimalAppend k g s ⟨x,c⟩) :
    Finished k g (loop select g g.tasks []) := by
  suffices go : ∀ todo s, Safe g s → History k g s →
      List.Pairwise (fun x y => y ∉ g.parents x) todo →
      (∀ x ∈ todo, x ∈ g.tasks) →
      (∀ x ∈ g.tasks, x ∈ s.map Job.name ∨ x ∈ todo) →
      Finished k g (loop select g todo s) from
    go _ _ ⟨by simp, by simp, fun _ => trivial⟩ .empty w.acyclic
      (fun _ h => h) (fun _ h => Or.inr h)
  intro todo
  induction todo with
  | nil =>
    intro s safe hist _ _ cover
    refine ⟨⟨rfl,rfl⟩,safe,?_,hist⟩
    intro x
    constructor
    · intro hx
      obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hx
      exact (safe.legal j hj).1
    · intro hx
      exact (cover _ hx).resolve_right (by simp)
  | cons x xs ih =>
    intro s safe hist topo sub cover
    obtain ⟨top,tail⟩ := List.pairwise_cons.mp topo
    have hx := sub x (by simp)
    have rest : ∀ y ∈ xs, y ∈ g.tasks := fun y hy => sub y (by simp [hy])
    rw [loop]
    split
    · rename_i old
      apply ih _ safe hist tail rest
      intro y hy
      rcases cover y hy with h | h
      · exact Or.inl h
      · rcases List.mem_cons.mp h with rfl | ht
        · exact Or.inl old
        · exact Or.inr ht
    · rename_i fresh
      have ready : ∀ a ∈ g.parents x, a ∈ s.map Job.name := by
        intro a ha
        obtain ⟨mem,ne⟩ := w.closed x hx a ha
        rcases cover a mem with done | todo
        · exact done
        · exact False.elim (top a ((List.mem_cons.mp todo).resolve_left ne) ha)
      obtain ⟨c,sel,opt⟩ := rule s x safe hx
      have next := extend_safe (j := ⟨x,c⟩) w safe hx fresh ready
        opt.node opt.duration (append_feasible opt.legal)
      simp only [sel]
      apply ih _ next (.step hist opt) tail rest
      intro y hy
      rcases cover y hy with h | h
      · exact Or.inl (List.mem_cons_of_mem x h)
      · rcases List.mem_cons.mp h with rfl | ht
        · exact Or.inl (List.mem_cons_self ..)
        · exact Or.inr ht

theorem complete (k : Policy) (g : Graph) (w : WellFormed g) (a : Admissible k g) :
    Finished k g (run scan k g) :=
  compose w _ fun _ _ safe hx => choose w a safe hx

theorem compiled_complete (k : Policy) (g : Graph) (w : WellFormed g) (a : Admissible k g) :
    Finished k g (run reduce k g) := by
  rw [← preserves]
  exact complete k g w a

theorem fastest_complete (g : Graph) (w : WellFormed g) :
    Finished .fastest g (run reduce .fastest g) :=
  compiled_complete _ _ w (.inl rfl)


/-- Equal speeds and one ready task. A forbidden first row wins every
unfiltered tie even though processor 1 is immediately available. -/
def blockedFirst : Graph where
  tasks := [0]
  nodes := [0,1]
  allowed _ p := p == 1
  duration _ _ := 1
  parents _ := []
  delay _ _ _ _ := 0
  weight _ := 1
  comm _ _ := 0
  now := 0

theorem blocked_valid : WellFormed blockedFirst := by
  constructor <;> simp [blockedFirst]

theorem unfiltered_counterexample (k : Policy) (h : k ≠ .fastest) :
    (run scan k blockedFirst).failed = true ∧
    (run scan k blockedFirst).ledger = [] ∧
    (run scan .fastest blockedFirst).ledger = [⟨0,⟨1,0,1⟩⟩] := by
  cases k <;> first | contradiction | decide +kernel

end PyLean.Heft.Dispatch
