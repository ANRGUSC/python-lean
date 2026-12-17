import PyLean.Ledger
namespace PyLean.Ledger

def makespan (xs : List Job) := (xs.map Job.stop).foldr max 0

def Optimal (p : Problem) (xs : List Job) : Prop :=
  Valid p xs ∧ ∀ ys, Valid p ys → makespan xs ≤ makespan ys

theorem beaten {p : Problem} {xs ys : List Job} (good : Valid p ys)
    (faster : makespan ys < makespan xs) : ¬Optimal p xs :=
  fun h => Nat.not_lt_of_ge (h.2 ys good) faster

theorem below {j : Job} {xs : List Job} (h : j ∈ xs) : j.stop ≤ makespan xs := by
  induction xs with
  | nil => simp at h
  | cons b xs ih =>
    change j.stop ≤ max b.stop (makespan xs)
    rcases List.mem_cons.mp h with rfl | mem
    · exact Nat.le_max_left _ _
    · exact Nat.le_trans (ih mem) (Nat.le_max_right _ _)

theorem present {p : Problem} {ys : List Job} (h : Valid p ys)
    (i : Nat) (hi : i < p.work.length) : ∃ a ∈ ys, a.task = i := by
  have e := h.1 i hi
  apply Classical.byContradiction
  intro miss
  have empty : ys.filter (fun j => j.task == i) = [] := by
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro a ha
    simp at ha
    exact miss ⟨a,ha⟩
  simp [empty] at e

theorem two {p : Problem} {ys : List Job} (h : Valid p ys) {j : Job} (hj : j ∈ ys)
    (speed : p.speed = [1,2]) (i w : Nat) (name : j.task = i) (work : p.work[i]? = some w)
    (even : w % 2 = 0) :
    (j.cpu = 0 ∧ j.stop = j.start + w) ∨ (j.cpu = 1 ∧ j.stop = j.start + w / 2) := by
  have a := (h.2 _ hj).1
  simp [legal,speed] at a
  have b := duration h hj
  rw [speed,name,work] at b
  have c : j.cpu = 0 ∨ j.cpu = 1 := by omega
  rcases c with l|r
  · simp [l] at b; omega
  · simp [r] at b; omega

theorem ready {p : Problem} {ys : List Job} (h : Valid p ys)
    {a b : Job} (ha : a ∈ ys) (hb : b ∈ ys)
    {d : Nat} (edge : (a.task, b.task, d) ∈ p.edges) :
    a.stop ≤ b.start ∧ (a.cpu = b.cpu ∨ a.stop + d ≤ b.start) := by
  have t := arrives h ha hb edge
  split at t
  · omega
  · rename_i heu
    simp at heu
    exact ⟨by omega,Or.inl heu.2⟩

theorem separate {p : Problem} {ys : List Job} (h : Valid p ys)
    {a b : Job} (ha : a ∈ ys) (hb : b ∈ ys)
    (diff : a.task ≠ b.task) :
    a.cpu ≠ b.cpu ∨ a.stop ≤ b.start ∨ b.stop ≤ a.start := by
  by_cases e : a.cpu = b.cpu
  · exact Or.inr (disjoint h ha hb diff e)
  · exact Or.inl e


theorem eligible {p : Problem} {ys : List Job} (h : Valid p ys) {a : Job}
    (ha : a ∈ ys) (i : Nat) (e : a.task = i)
    (pin : p.eligible[i]? = some [0]) : a.cpu = 0 := by
  have m := (h.2 a ha).1
  simp [legal,e,pin] at m
  exact m.1.1.1.2

theorem releases {p : Problem} {ys : List Job} (h : Valid p ys) {a : Job}
    (ha : a ∈ ys) (off : p.resume = false) : p.release ≤ a.start := by
  have m := (h.2 a ha).1
  simp [legal,off] at m
  exact m.2

theorem resumed {p : Problem} {ys : List Job} (h : Valid p ys) {a : Job}
    (ha : a ∈ ys) (on : p.resume = true) (e : a.task = 0) :
    a.cpu = 0 ∧ a.start = 0 := by
  have m := (h.2 a ha).1
  simp [legal,on,e] at m
  exact m.2

end PyLean.Ledger
