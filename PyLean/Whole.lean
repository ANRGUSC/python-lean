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

theorem extend_safe {g : Graph} {s : Ledger} {j : Job}
    (w : WellFormed g) (safe : Safe g s)
    (job : j.name ∈ g.tasks) (fresh : j.name ∉ s.map Job.name)
    (ready : ∀ a ∈ g.parents j.name, a ∈ s.map Job.name)
    (proc : j.pick.node ∈ g.nodes)
    (dur : j.pick.stop = j.pick.start + g.duration j.name j.pick.node)
    (feat : Feasible g.now (row g s j.name j.pick.node) j.pick.start) :
    Safe g (j :: s) := by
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
      have after := extend_safe w safe known fresh ready best.1 best.2.1 best.2.2.1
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


/-- Permission characterization for the original loop. Tasks already in
    the supplied ledger are skipped, even when their eligibility is narrow. -/
def AllOpen (g : Graph) (todo : List Nat) (s : Ledger) : Prop :=
  ∀ x ∈ todo, x ∉ s.map Job.name → ∀ p ∈ g.nodes, g.allowed x p = true

private theorem necessary (g : Graph) (todo : List Nat) (s : Ledger)
    (success : (loop Python.decision g todo s).failed = false) :
    AllOpen g todo s := by
  induction todo generalizing s with
  | nil => intro x hx; contradiction
  | cons x xs ih =>
    rw [loop] at success
    split at success
    · rename_i skip
      intro y hy fresh
      rcases List.mem_cons.mp hy with he | later
      · exact False.elim (fresh (he.symm ▸ skip))
      · exact ih _ success y later fresh
    ·
      cases hc : (Python.decision (view g s x)).choice with
      | none => simp [hc] at success
      | some c =>
        simp only [hc] at success
        have all : ∀ p ∈ g.nodes, g.allowed x p = true := by
          intro p hp
          apply Classical.byContradiction
          intro ha
          have blocked : ¬ Unrestricted (view g s x) :=
            fun un => ha (un (row g s x p) (List.mem_map_of_mem hp))
          obtain ⟨id, err⟩ := constraint_failure _ rfl blocked
          rw [err] at hc
          contradiction
        intro y hy fresh
        by_cases same : y = x
        · subst y; exact all
        · exact ih (⟨x,c⟩ :: s) success y ((List.mem_cons.mp hy).resolve_left same)
            (by simp [same, fresh])

private theorem agree (g : Graph) (w : WellFormed g) (todo : List Nat) (s : Ledger)
    (sub : ∀ x ∈ todo, x ∈ g.tasks) (h : AllOpen g todo s) :
    loop Python.decision g todo s = loop Patched.source g todo s := by
  induction todo generalizing s with
  | nil => rfl
  | cons x xs ih =>
    have rest : ∀ y ∈ xs, y ∈ g.tasks := fun y hy => sub y (by simp [hy])
    have later : AllOpen g xs s := fun y hy => h y (by simp [hy])
    rw [loop, loop]
    by_cases old : x ∈ s.map Job.name
    · simpa only [ite_eq_left old] using ih s rest later
    · obtain ⟨p, hp, _⟩ := w.eligible x (sub x (by simp))
      have ne : (view g s x).rows ≠ [] :=
        List.ne_nil_of_mem (show row g s x p ∈ (view g s x).rows from List.mem_map_of_mem hp)
      have filter : (view g s x).rows.filter Row.allowed = (view g s x).rows := by
        apply List.filter_eq_self.mpr
        intro q hq
        obtain ⟨n, hn, rfl⟩ := List.mem_map.mp hq
        exact h x (by simp) old n hn
      have same : Python.decision (view g s x) = Patched.source (view g s x) := by
        rw [decision_preserves, Patched.equivalent]
        unfold run Patched.decideTask
        rw [filter]
        cases e : (view g s x).rows with
        | nil => contradiction
        | cons => rfl
      simp only [ite_eq_right old, same]
      split
      · rfl
      · apply ih _ rest
        intro y hy fresh
        exact later y hy (fun mem => fresh (List.mem_cons_of_mem _ mem))

theorem original_complete (g : Graph) (w : WellFormed g) (s : Ledger)
    (initial : Safe g s) (h : AllOpen g g.tasks s) :
    Complete g s (execute Python.decision g s) := by
  have sub : ∀ x ∈ order g, x ∈ g.tasks := by intro x hx; simpa [order] using hx
  rw [execute, agree g w _ _ sub (fun x hx => h x (sub x hx))]
  exact patched_complete g w s initial

/-- Whole-graph counterpart of exact_boundary, including partial schedules. -/
theorem original_boundary (g : Graph) (w : WellFormed g) (s : Ledger)
    (initial : Safe g s) :
    (execute Python.decision g s).failed = false ↔ AllOpen g g.tasks s := by
  constructor
  · intro success x hx
    exact necessary g (order g) s success x (by simpa [order] using hx)
  · intro h
    exact (original_complete g w s initial h).success.1


/-- Equal-ranked tasks keep their original topological order. This is the
    effect of the descending reversed-index secondary key in heft_rank_sort. -/
theorem stable_ties (g : Graph) {a b : Nat}
    (earlier : List.Sublist [a,b] g.tasks)
    (tie : scores g g.tasks a = scores g g.tasks b) :
    List.Sublist [a,b] (order g) := by
  let k := scores g g.tasks
  exact List.pair_sublist_mergeSort (le := fun x y => decide (k y ≤ k x))
    (by intro x y z; simp; omega) (by intro x y; simp; omega)
    (by simp [k, tie]) earlier


/-- Change the common fixed-point scale used in both average costs.
    Actual placement arithmetic remains in the original unit. -/
def rescale (k : Nat) (g : Graph) : Graph :=
  { g with weight := fun x => k * g.weight x, comm := fun a b => k * g.comm a b }

private theorem scaled_max (k : Nat) (f : Nat → Nat) (xs : List Nat) :
    (xs.map (fun x => k * f x)).foldr max 0 = k * (xs.map f).foldr max 0 := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    simp only [List.map_cons, List.foldr_cons, ih, Nat.mul_max_mul_left]

theorem scores_scale (k : Nat) (g : Graph) (xs : List Nat) (x : Nat) :
    scores (rescale k g) xs x = k * scores g xs x := by
  induction xs generalizing x with
  | nil => simp [scores]
  | cons a xs ih =>
    have he :
        (fun y => if a ∈ (rescale k g).parents y then
            scores (rescale k g) xs y + (rescale k g).comm a y else 0) =
        (fun y => k * (if a ∈ g.parents y then scores g xs y + g.comm a y else 0)) := by
      funext y
      rw [ih]
      by_cases h : a ∈ g.parents y <;> simp [rescale, h, Nat.mul_add]
    by_cases hx : x = a
    · simp only [scores, ite_eq_left hx, he, scaled_max, Nat.mul_add]
      rfl
    · simp only [scores, ite_eq_right hx, ih]

/-- Multiplying all rank inputs by one positive factor changes neither
    priorities nor the relative order of ties. -/
theorem order_scale (k : Nat) (positive : 0 < k) (g : Graph) :
    order (rescale k g) = order g := by
  unfold order
  change g.tasks.mergeSort (fun a b =>
    decide (scores (rescale k g) g.tasks b ≤ scores (rescale k g) g.tasks a)) = _
  simp only [scores_scale, Nat.mul_le_mul_left_iff positive]


/-- Two dependent unit tasks. Only processor 1 may run the child. -/
def chain : Graph where
  tasks := [0,1]
  nodes := [0,1]
  allowed x p := x == 0 || p == 1
  duration _ _ := 1
  parents x := if x = 1 then [0] else []
  delay _ _ p q := if p = q then 0 else 2
  weight _ := 1
  comm _ _ := 1
  now := 0

theorem chain_valid : WellFormed chain := by
  constructor <;> simp [chain]

theorem chain_order : order chain = [0, 1] := by
  change [0, 1].mergeSort (fun a b =>
    decide (scores chain chain.tasks b ≤ scores chain chain.tasks a)) = _
  rw [List.mergeSort_pair]
  simp [scores, chain]

/-- The original stops after one placement, preserving the prefix. -/
theorem chain_original :
    (execute Python.decision chain []).failed = true ∧
    (execute Python.decision chain []).ledger = [⟨0,⟨0,0,1⟩⟩] := by
  rw [original_preserves, execute, chain_order]
  decide +kernel

/-- The fix places the child after the two-tick transfer. -/
theorem chain_patched :
    Complete chain [] (execute Patched.source chain []) ∧
    (execute Patched.source chain []).ledger = [⟨1,⟨1,3,4⟩⟩,⟨0,⟨0,0,1⟩⟩] := by
  refine ⟨from_empty chain chain_valid, ?_⟩
  rw [patched_preserves, execute, chain_order]
  decide +kernel

end PyLean.Heft.Whole
