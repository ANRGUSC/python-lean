import PyLean.WholeModel

namespace PyLean.Heft.Whole

/-- Edges are supplied as parent lists. Topological order rules out a
    later task being a parent of an earlier one. -/
structure WellFormed (g : Graph) : Prop where
  unique : g.tasks.Nodup
  nodes : g.nodes.Nodup
  acyclic : g.tasks.Pairwise (fun x y => y ∉ g.parents x)
  closed : ∀ x ∈ g.tasks, ∀ a ∈ g.parents x, a ∈ g.tasks ∧ a ≠ x
  positive : ∀ x ∈ g.tasks, 0 < g.weight x
  runtime : ∀ x ∈ g.tasks, ∀ p ∈ g.nodes, 0 < g.duration x p
  eligible : ∀ x ∈ g.tasks, ∃ p ∈ g.nodes, g.allowed x p = true

private theorem lower {v : Nat} {xs : List Nat} (h : v ∈ xs) : v ≤ xs.foldr max 0 := by
  induction xs with
  | nil => simp at h
  | cons a xs ih =>
    rw [List.foldr_cons]
    rcases List.mem_cons.mp h with rfl | he
    · exact Nat.le_max_left _ _
    · exact Nat.le_trans (ih he) (Nat.le_max_right _ _)

private theorem decreases (g : Graph) (xs : List Nat)
    (uniq : xs.Nodup) (topo : xs.Pairwise (fun x y => y ∉ g.parents x))
    (pos : ∀ x ∈ xs, 0 < g.weight x) (a b : Nat)
    (ha : a ∈ xs) (hb : b ∈ xs) (ne : a ≠ b) (edge : a ∈ g.parents b) :
    scores g xs b < scores g xs a := by
  induction xs with
  | nil => simp at ha
  | cons x xs ih =>
    obtain ⟨dis, unique⟩ := List.nodup_cons.mp uniq
    obtain ⟨out, tail⟩ := List.pairwise_cons.mp topo
    have bn : b ≠ x := by
      rintro rfl
      rcases List.mem_cons.mp ha with he | ht
      · exact ne he
      · exact out a ht edge
    have rest := (List.mem_cons.mp hb).resolve_left bn
    by_cases an : a = x
    · subst a
      have bound := lower (v := scores g xs b + g.comm x b)
        (xs := xs.map (fun y => if x ∈ g.parents y then scores g xs y + g.comm x y else 0))
        (List.mem_map.mpr ⟨b, rest, by simp [edge]⟩)
      have weight := pos x (by simp)
      simp only [scores, ite_eq_right bn, ite_eq_left rfl]
      omega
    · simp only [scores, ite_eq_right bn, ite_eq_right an]
      exact ih unique tail (fun y hy => pos y (by simp [hy]))
        ((List.mem_cons.mp ha).resolve_left an) rest

theorem rank_edge {g : Graph} (w : WellFormed g) {a b : Nat}
    (hb : b ∈ g.tasks) (edge : a ∈ g.parents b) :
    scores g g.tasks b < scores g g.tasks a := by
  obtain ⟨ha,ne⟩ := w.closed b hb a edge
  exact decreases g _ w.unique w.acyclic w.positive a b ha hb ne edge

def Ranked (g : Graph) (todo : List Nat) : Prop :=
  todo.Pairwise (fun a b => scores g g.tasks b ≤ scores g g.tasks a)

theorem sorted (g : Graph) : Ranked g (order g) := by
  let k := scores g g.tasks
  have h := List.pairwise_mergeSort (le := fun a b => decide (k b ≤ k a))
    (by intro a b c; simp; omega) (by intro a b; simp; omega) g.tasks
  simpa only [Ranked, order, decide_eq_true_eq, k] using h


/-- Membership in a final ledger requires a real, eligible processor, the
    exact duration, and every predecessor present early enough for transfer. -/
def Legal (g : Graph) (s : Ledger) (j : Job) : Prop :=
  j.name ∈ g.tasks ∧ j.pick.node ∈ g.nodes ∧ g.allowed j.name j.pick.node = true ∧
  j.pick.stop = j.pick.start + g.duration j.name j.pick.node ∧
  ∀ a ∈ g.parents j.name, ∃ parent ∈ s, parent.name = a ∧
    parent.pick.stop + g.delay a j.name parent.pick.node j.pick.node ≤ j.pick.start

structure Safe (g : Graph) (s : Ledger) : Prop where
  unique : (s.map Job.name).Nodup
  legal : ∀ j ∈ s, Legal g s j
  ordered : ∀ p, Ordered 0 (calendar p s)

/-- A mathematical contract for the placement made in this partial schedule.
    Compares against all feasible start times, without using the slot finder. -/
def Best (g : Graph) (s : Ledger) (j : Job) : Prop :=
  j.pick.node ∈ g.nodes ∧ j.pick.stop = j.pick.start + g.duration j.name j.pick.node ∧
    Feasible g.now (row g s j.name j.pick.node) j.pick.start ∧
    ∀ p ∈ g.nodes, ∀ t, Feasible g.now (row g s j.name p) t →
      j.pick.stop ≤ t + g.duration j.name p

/-- Each extension preserves the previous ledger and is locally optimal.
    Previously scheduled tasks need no optimality assumption. -/
inductive Greedy (g : Graph) (start : Ledger) : Ledger → Prop
  | base : Greedy g start start
  | add {s j} : Greedy g start s → Best g s j → Greedy g start (j :: s)

private theorem lookup_sound {s : Ledger} {a : Nat} (h : a ∈ s.map Job.name) :
    ∃ j ∈ s, j.name = a ∧ lookup s a = j.pick := by
  obtain ⟨j, hj, eq⟩ := List.mem_map.mp h
  unfold lookup
  split
  · rename_i v hv
    exact ⟨v, List.mem_of_find?_eq_some hv, by have h := List.find?_some hv; simpa using h, rfl⟩
  · rename_i hnone
    exact False.elim ((List.find?_eq_none.mp hnone) j hj (by simp [eq]))

private theorem named_ordered (name prev t d : Nat) (bs : List Interval) (pos : 0 < d)
    (ord : Ordered prev bs) (lo : prev ≤ t) (free : Free t d bs) :
    Ordered prev (insert ⟨name,t,t+d⟩ bs) := by
  induction bs generalizing prev with
  | nil => simp [insert, Ordered, lo]
  | cons b bs ih =>
    obtain ⟨h₁, h₂, h₃⟩ := ord
    have hf := free b (by simp)
    rw [insert]
    split
    · rename_i hb
      simp [before] at hb
      exact ⟨h₁, h₂, ih _ h₃ (by omega) (fun c hc => free c (by simp [hc]))⟩
    · rename_i hb
      simp [before] at hb
      exact ⟨lo, Nat.le_add_right _ _, by
        exact ⟨by change t + d ≤ b.start; omega, h₂, h₃⟩⟩

/-- The one-step selector uses task 0 as the fresh task placeholder. Bind
    its insertion argument to the actual task ID before the bisect write.
    Old intervals, including any genuine task 0, are left untouched. -/
theorem named_write (g : Graph) (s : Ledger) (j : Job) :
    timelines g (j :: s) =
      commit (fun i => Python.insert { i with task := j.name }) j.pick (view g s j.name).rows := by
  simp [timelines, calendar, commit, view, row, Function.comp_def, Job.interval,
    insert_preserves, eq_comm]
  intro p _; rfl

private theorem preserve {g : Graph} {s : Ledger} {j : Job}
    (w : WellFormed g) (safe : Safe g s)
    (job : j.name ∈ g.tasks) (fresh : j.name ∉ s.map Job.name)
    (ready : ∀ a ∈ g.parents j.name, a ∈ s.map Job.name)
    (best : Best g s j) :
    Safe g (j :: s) := by
  obtain ⟨proc, dur, feat, _⟩ := best
  refine ⟨List.nodup_cons.mpr ⟨fresh,safe.unique⟩, ?_, ?_⟩
  · intro k hk
    rcases List.mem_cons.mp hk with rfl | hold
    · refine ⟨job, proc, feat.1, dur, ?_⟩
      intro a ha
      obtain ⟨b,hb,beq,hlookup⟩ := lookup_sound (ready a ha)
      refine ⟨b, List.mem_cons_of_mem _ hb, beq, ?_⟩
      have h := feat.2.2.1 (arrival g s k.name k.pick.node a) (List.mem_map_of_mem ha)
      simpa [arrival, hlookup] using h
    · obtain ⟨known,p,ok,d,parents⟩ := safe.legal k hold
      refine ⟨known,p,ok,d,?_⟩
      intro a ha
      obtain ⟨b,hb,h⟩ := parents a ha
      exact ⟨b, List.mem_cons_of_mem _ hb, h⟩
  · intro p
    simp only [calendar]
    split
    · rename_i h
      subst p
      unfold Job.interval
      rw [dur]
      exact named_ordered _ _ _ _ _ (w.runtime _ job _ proc)
        (safe.ordered _) (Nat.zero_le _) feat.2.2.2
    · exact safe.ordered _


private theorem progress {g : Graph} {s : Ledger} {x : Nat}
    (w : WellFormed g) (safe : Safe g s) (known : x ∈ g.tasks) :
    ∃ c, (Patched.decideTask (view g s x)).choice = some c ∧ Best g s ⟨x,c⟩ := by
  obtain ⟨p, hp, ok⟩ := w.eligible x known
  have mem : row g s x p ∈ (view g s x).rows := List.mem_map_of_mem hp
  have valid : Valid (view g s x) := by
    refine ⟨rfl, List.ne_nil_of_mem mem, ?_, ?_⟩
    · simpa [view, row, Function.comp_def] using w.nodes
    · intro q hq
      obtain ⟨n,hn,rfl⟩ := List.mem_map.mp hq
      exact ⟨safe.ordered n, w.runtime x known n hn⟩
  have slot : HasFeasible (view g s x) :=
    ⟨_, mem, _, (earliest_correct g.now (row g s x p) ok (safe.ordered p)).1⟩
  obtain ⟨q,hq,t,feas,low,eq⟩ := Patched.target_minimum _ valid slot
  obtain ⟨n,hn,rfl⟩ := List.mem_map.mp hq
  refine ⟨⟨n,t,t+g.duration x n⟩, ?_, hn, rfl, feas, ?_⟩
  · rw [eq]; rfl
  · intro m hm v fv
    exact low _ (List.mem_map_of_mem (f := row g s x) hm) v fv

/-- A completed run contains every graph task, each once, and no external
    entries. Its calendars are ordered, and its new jobs are greedily chosen. -/
structure Complete (g : Graph) (start : Ledger) (r : Result) : Prop where
  success : r.failed = false ∧ r.offender = none
  safe : Safe g r.ledger
  covers : ∀ x, x ∈ r.ledger.map Job.name ↔ x ∈ g.tasks
  greedy : Greedy g start r.ledger

private theorem finish {g : Graph} (w : WellFormed g) (start : Ledger) (todo : List Nat)
    (s : Ledger) (safe : Safe g s) (hist : Greedy g start s)
    (ranked : Ranked g todo) (sub : ∀ x ∈ todo, x ∈ g.tasks)
    (cover : ∀ x ∈ g.tasks, x ∈ s.map Job.name ∨ x ∈ todo) :
    Complete g start (loop Patched.decideTask g todo s) := by
  induction todo generalizing s with
  | nil =>
    refine ⟨⟨rfl,rfl⟩,safe,?_,hist⟩
    intro x
    constructor
    · intro hx
      obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hx
      exact (safe.legal j hj).1
    · intro hx
      exact (cover _ hx).resolve_right (by simp)
  | cons x xs ih =>
    have known := sub x (by simp)
    have rest : ∀ y ∈ xs, y ∈ g.tasks := fun y hy => sub y (by simp [hy])
    obtain ⟨top, sortedTail⟩ := List.pairwise_cons.mp ranked
    rw [loop]
    split
    · rename_i old
      apply ih s safe hist sortedTail rest
      intro y hy
      rcases cover _ hy with h | h
      · exact Or.inl h
      · rcases List.mem_cons.mp h with rfl | ht
        · exact Or.inl old
        · exact Or.inr ht
    · rename_i fresh
      have ready : ∀ a ∈ g.parents x, a ∈ s.map Job.name := by
        intro a ha
        obtain ⟨ha',ne⟩ := w.closed x known a ha
        rcases cover a ha' with placed | later
        · exact placed
        · have h := top a ((List.mem_cons.mp later).resolve_left ne)
          exact False.elim (Nat.not_le_of_lt (rank_edge w known ha) h)
      obtain ⟨c,choice,best⟩ := progress w safe known
      have after := preserve w safe known fresh ready best
      simp only [choice]
      apply ih _ after (.add hist best) sortedTail rest
      intro y hy
      rcases cover _ hy with h | h
      · exact Or.inl (List.mem_cons_of_mem x h)
      · rcases List.mem_cons.mp h with rfl | ht
        · exact Or.inl (List.mem_cons_self ..)
        · exact Or.inr ht

theorem patched_complete (g : Graph) (w : WellFormed g) (start : Ledger)
    (initial : Safe g start) :
    Complete g start (execute Patched.source g start) := by
  rw [patched_preserves]
  apply finish w start (order g) start initial .base (sorted g)
  · intro x h; simpa [order] using h
  · intro x h; exact Or.inr (by simpa [order] using h)

theorem from_empty (g : Graph) (w : WellFormed g) :
    Complete g [] (execute Patched.source g []) := by
  exact patched_complete g w [] ⟨by simp, by simp, fun _ => trivial⟩


private theorem inserted (i t : Interval) (bs : List Interval) :
    i ∈ insert t bs ↔ i = t ∨ i ∈ bs := by
  induction bs with
  | nil => simp [insert]
  | cons b bs ih =>
    rw [insert]
    split
    · simp only [List.mem_cons, ih]
      exact or_left_comm
    · exact List.mem_cons

/-- No entry can disappear or be invented when projecting a ledger to a
    processor's output calendar. -/
theorem calendar_iff (s : Ledger) (p : Nat) (i : Interval) :
    i ∈ calendar p s ↔ ∃ j ∈ s, j.pick.node = p ∧ j.interval = i := by
  induction s with
  | nil => simp [calendar]
  | cons b bs ih =>
    simp only [calendar, List.mem_cons, or_and_right, exists_or, exists_eq_left]
    by_cases h : b.pick.node = p
    · simp [h, inserted, ih, eq_comm]
    · simp [h, ih]

/-- A run extends its supplied schedule and preserves every pre-existing
    entry verbatim. -/
theorem Greedy.retains {g : Graph} {start s : Ledger} (h : Greedy g start s)
    {j : Job} (hj : j ∈ start) : j ∈ s := by
  induction h with
  | base => exact hj
  | add _ _ ih => exact List.mem_cons_of_mem _ ih

end PyLean.Heft.Whole
