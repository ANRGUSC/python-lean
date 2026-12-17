/- A policy-independent certificate for completed execution traces.
   All times in an instance have the same exact nonnegative tick unit. -/
namespace PyLean.Ledger

structure Job where
  task : Nat
  cpu : Nat
  start : Nat
  stop : Nat

structure Problem where
  work : List Nat
  speed : List Nat
  eligible : List (List Nat)
  edges : List (Nat × Nat × Nat)
  release : Nat
  resume : Bool
  localDelay : Bool

def legal (p : Problem) (j : Job) : Bool :=
  j.task < p.work.length && j.cpu < p.speed.length &&
  (p.eligible[j.task]?.getD []).contains j.cpu &&
  j.start < j.stop &&
  (j.stop - j.start) * (p.speed[j.cpu]?.getD 0) == (p.work[j.task]?.getD 0) &&
  (if p.resume && j.task == 0 then j.cpu == 0 && j.start == 0 else decide (p.release ≤ j.start))

def compatible (p : Problem) (a b : Job) : Bool :=
  (a.task == b.task || a.cpu != b.cpu || a.stop ≤ b.start || b.stop ≤ a.start) &&
  p.edges.all (fun (u,v,d) =>
    u != a.task || v != b.task ||
    decide (a.stop + (if p.localDelay || a.cpu != b.cpu then d else 0) ≤ b.start))

def once (xs : List Job) (i : Nat) : Bool :=
  (xs.filter (fun j => j.task == i)).length == 1

def check (p : Problem) (xs : List Job) : Bool :=
  (List.range p.work.length).all (once xs) &&
  xs.all (fun a => legal p a && xs.all (compatible p a))

def Valid (p : Problem) (xs : List Job) : Prop :=
  (∀ i, i < p.work.length → (xs.filter (fun j => j.task == i)).length = 1) ∧
  ∀ a ∈ xs, legal p a = true ∧ ∀ b ∈ xs, compatible p a b = true

theorem reflect (p : Problem) (xs : List Job) : check p xs = true ↔ Valid p xs := by
  simp [check, Valid, once, List.all_eq_true]

theorem disjoint {p : Problem} {xs : List Job} (ok : Valid p xs)
    {a b : Job} (ha : a ∈ xs) (hb : b ∈ xs) (different : a.task ≠ b.task)
    (same : a.cpu = b.cpu) : a.stop ≤ b.start ∨ b.stop ≤ a.start := by
  have h := (ok.2 a ha).2 b hb
  simp [compatible, different, same] at h
  exact h.1

theorem arrives {p : Problem} {xs : List Job} (ok : Valid p xs)
    {a b : Job} (ha : a ∈ xs) (hb : b ∈ xs)
    {d : Nat} (edge : (a.task, b.task, d) ∈ p.edges) :
    a.stop + (if p.localDelay || a.cpu != b.cpu then d else 0) ≤ b.start := by
  have h := (ok.2 a ha).2 b hb
  simp only [compatible, Bool.and_eq_true, List.all_eq_true] at h
  simpa using h.2 _ edge

theorem duration {p : Problem} {xs : List Job} (ok : Valid p xs)
    {a : Job} (ha : a ∈ xs) :
    a.start < a.stop ∧ (a.stop - a.start) * (p.speed[a.cpu]?.getD 0) =
        (p.work[a.task]?.getD 0) := by
  have h := (ok.2 a ha).1
  simp [legal] at h
  exact ⟨h.1.1.2, h.1.2⟩

end PyLean.Ledger
