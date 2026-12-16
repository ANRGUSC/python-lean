import PyLean.Source

namespace PyLean.Heft


/-- Target uses a single guard per interval, including the initial gap. -/
def slot (r d : Nat) : Nat → List Interval → Nat
  | prev, [] => max r prev
  | prev, b :: bs =>
    if max r prev + d ≤ b.start then max r prev else slot r d b.stop bs

theorem between_eq (r d : Nat) (left : Interval) (bs : List Interval) :
    Python.between r d left bs = slot r d left.stop bs := by
  induction bs generalizing left with
  | nil => rfl
  | cons b bs ih =>
    rw [Python.between, slot, ih]
    split <;> split <;> try split
    all_goals omega

theorem start_eq (r d : Nat) (bs : List Interval) :
    Python.start r d bs = slot r d 0 bs := by
  cases bs <;> simp [Python.start, slot, between_eq]

def ready (now : Nat) : List Transfer → Nat
  | [] => now
  | a :: as => max (a.parentEnd + a.delay) (ready now as)

theorem release_eq (now : Nat) (as : List Transfer) :
    Python.release now as = ready now as := by
  have go (xs : List Transfer) (u v : Nat) : ready (max u v) xs = max v (ready u xs) := by
    induction xs with
    | nil => simp [ready, Nat.max_comm]
    | cons a xs ih => rw [ready, ready, ih]; omega
  induction as generalizing now with
  | nil => rfl
  | cons a as ih =>
    change Python.release (max now (a.parentEnd + a.delay)) as = _
    rw [ih, go, ready]

theorem ready_le (now t : Nat) (as : List Transfer) :
    ready now as ≤ t ↔ now ≤ t ∧ ∀ a ∈ as, a.parentEnd + a.delay ≤ t := by
  induction as with
  | nil => simp [ready]
  | cons a as ih => simp [ready, Nat.max_le, ih, and_left_comm]

theorem ordered_after (prev : Nat) (bs : List Interval) (h : Ordered prev bs) :
    ∀ b ∈ bs, prev ≤ b.start := by
  induction bs generalizing prev with
  | nil => simp
  | cons b bs ih =>
    obtain ⟨h₁, h₂, h₃⟩ := h
    intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact h₁
    · exact Nat.le_trans (Nat.le_trans h₁ h₂) (ih _ h₃ c hc)

/-- The slot satisfies all intervals and precedes every other feasible start.
No time horizon, processor-count or gap-count bound. -/
theorem slot_least (r d prev : Nat) (bs : List Interval) (ord : Ordered prev bs) :
    let t := slot r d prev bs
    max r prev ≤ t ∧ Free t d bs ∧
      ∀ s, max r prev ≤ s → Free s d bs → t ≤ s := by
  induction bs generalizing prev with
  | nil => simp [slot, Free]
  | cons b bs ih =>
    obtain ⟨h₁, h₂, h₃⟩ := ord
    rw [slot]
    split
    · rename_i fits
      refine ⟨Nat.le_refl _, ?_, fun _ h _ => h⟩
      intro c hc
      left
      rcases List.mem_cons.mp hc with rfl | hc
      · exact fits
      · have := ordered_after _ _ h₃ c hc
        omega
    · rename_i misses
      obtain ⟨lower, free, least⟩ := ih _ h₃
      refine ⟨by omega, ?_, ?_⟩
      · intro c hc
        rcases List.mem_cons.mp hc with rfl | hc
        · right; omega
        · exact free c hc
      · intro s hs fs
        have := fs b (by simp)
        exact least s (by omega) (fun c hc => fs c (by simp [hc]))

def earliest (now : Nat) (p : Row) : Nat :=
  slot (ready now p.parents) p.duration 0 p.busy

theorem earliest_correct (now : Nat) (p : Row) (allowed : p.allowed = true)
    (ord : Ordered 0 p.busy) :
    Feasible now p (earliest now p) ∧ ∀ t, Feasible now p t → earliest now p ≤ t := by
  obtain ⟨lower, free, least⟩ := slot_least (ready now p.parents) p.duration 0 p.busy ord
  simp only [Nat.max_zero] at lower least
  obtain ⟨hn, hp⟩ := (ready_le _ _ _).mp lower
  exact ⟨⟨allowed, hn, hp, free⟩,
    fun t h => least t ((ready_le _ _ _).mpr ⟨h.2.1, h.2.2.1⟩) h.2.2.2⟩

end PyLean.Heft
