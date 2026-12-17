import PyLean.WholeModel

/- Common append-only dispatch over an ordered, ready list of tasks.
   MET and FastestNode order by duration. For positive fixed work this
   agrees with decreasing speed. Only FastestNode prefilters eligibility. -/
namespace PyLean.Heft.Dispatch
open Whole

inductive Policy where
  | completion | start | execution | available | fastest
  deriving DecidableEq

def candidates (k : Policy) (ps : List Row) :=
  if k = .fastest then ps.filter Row.allowed else ps

def freeAt (now : Nat) (p : Row) :=
  (p.busy.getLast?.map Interval.stop).getD now

def bid (release : Nat → List Transfer → Nat) (now : Nat) (p : Row) : Choice :=
  let t := max (freeAt now p) (release now p.parents)
  ⟨p.node, t, t + p.duration⟩

def score (k : Policy) (now : Nat) (p : Row) (start : Nat) :=
  match k with
  | .completion => start + p.duration
  | .start => start
  | .execution | .fastest => p.duration
  | .available => freeAt now p

def key (k : Policy) (now : Nat) (item : Row × Choice) : Nat :=
  score k now item.1 item.2.start

abbrev offer (now : Nat) (p : Row) := (p, bid ready now p)
abbrev read (release : Nat → List Transfer → Nat) (now : Nat) (p : Row) :
    Except Nat (Row × Choice) := .ok (p, bid release now p)

def scan (k : Policy) (now : Nat) (ps : List Row) :=
  Scan.loop (key k now) (read Python.release now) (candidates k ps) none

def reduce (k : Policy) (now : Nat) (ps : List Row) :=
  Scan.reduce (key k now) (read ready now) (candidates k ps)

theorem compile (k : Policy) (now : Nat) (ps : List Row) :
    scan k now ps = reduce k now ps := by
  apply Scan.compile
  intro p
  simp [read, bid, release_eq]

/-- Append legality has a stronger calendar requirement than arbitrary
    insertion. Every old booking must finish by the proposed start. -/
def AppendAt (now : Nat) (p : Row) (t : Nat) : Prop :=
  p.allowed = true ∧ now ≤ t ∧ (∀ a ∈ p.parents, a.parentEnd + a.delay ≤ t) ∧
    ∀ b ∈ p.busy, b.stop ≤ t

private theorem tail_bound (xs : List Interval) (prev : Nat) (h : Ordered prev xs)
    (d : Nat) (b : Interval) (mem : b ∈ xs) :
    b.stop ≤ (xs.getLast?.map Interval.stop).getD d := by
  induction xs generalizing b prev with
  | nil => simp at mem
  | cons a xs ih =>
    obtain ⟨_,_,ord⟩ := h
    cases xs with
    | nil => simp at mem; subst b; simp
    | cons c cs =>
      simp only [List.getLast?_cons_cons]
      rcases List.mem_cons.mp mem with eq | inRest
      · subst b
        exact Nat.le_trans (Nat.le_trans ord.1 ord.2.1) (ih _ ord c (by simp))
      · exact ih _ ord b inRest

private theorem earliest (now : Nat) (p : Row) (allow : p.allowed = true)
    (ord : Ordered 0 p.busy) : AppendAt now p (bid ready now p).start := by
  obtain ⟨h,hs⟩ := (ready_le now (bid ready now p).start p.parents).mp
    (Nat.le_max_right _ _)
  exact ⟨allow,h,hs,fun b mem =>
    Nat.le_trans (tail_bound _ 0 ord now b mem) (Nat.le_max_left _ _)⟩

private theorem lowerBound (now : Nat) (p : Row) (t : Nat) (h : AppendAt now p t) :
    (bid ready now p).start ≤ t := by
  refine Nat.max_le.mpr ⟨?_,(ready_le now t p.parents).mpr ⟨h.2.1,h.2.2.1⟩⟩
  unfold freeAt
  cases eq : p.busy.getLast? with
  | none => exact h.2.1
  | some b => exact h.2.2.2 b (List.mem_of_getLast? eq)

/-- Compare the chosen bid to *every* legal append time on *every*
    candidate. The order and score are independent of the scan's output. -/
theorem minimum (k : Policy) (now : Nat) (ps : List Row)
    (ne : candidates k ps ≠ [])
    (ok : ∀ p ∈ candidates k ps, p.allowed = true ∧ Ordered 0 p.busy) :
    ∃ p ∈ candidates k ps, scan k now ps = .ok (some (offer now p)) ∧
      AppendAt now p (bid ready now p).start ∧
      ∀ q ∈ candidates k ps, ∀ t, AppendAt now q t →
        score k now p (bid ready now p).start ≤ score k now q t := by
  obtain ⟨p,hp,sel,low⟩ :=
    Scan.minimum (key k now) (read ready now) (offer now) _ ne (fun _ _ => rfl)
  refine ⟨p,hp,(compile k now ps).trans sel,
    earliest now p (ok p hp).1 (ok p hp).2,?_⟩
  intro q hq t legal
  apply Nat.le_trans (low q hq)
  have le := lowerBound now q t legal
  change score k now q (bid ready now q).start ≤ score k now q t
  cases k <;> simp [score, le]

abbrev SelectFn := Policy → Nat → List Row → Except Nat (Option (Row × Choice))

def decide (select : SelectFn) (k : Policy) (i : Input) : Observation :=
  match select k i.now i.rows with
  | .ok (some (p,c)) =>
    if p.allowed then observe insert i.rows (.ok (some c))
    else observe insert i.rows (.error p.node)
  | _ => ⟨none,some "ConstraintViolation",none,snapshot i.rows⟩

def run (select : SelectFn) (k : Policy) (g : Graph) :=
  loop (decide select k) g g.tasks []

theorem preserves (k : Policy) (g : Graph) : run scan k g = run reduce k g := by
  rw [show scan = reduce from funext fun k => funext fun now => funext (compile k now)]

end PyLean.Heft.Dispatch
