import PyLean.TextFixtures
import PyLean.Applications
import PyLean.Pure

namespace PyLean.Text

/-- Independent exact-text semantics to the *old general compiler's* result.
The bridge reuses the checked application summary rather than assuming that the
two elaborators agree. Integer-only argument domain, with one call frame. -/
theorem triangular_bridge (n : Int) :
    (semantics p036Src [n]).map embed =
      some (Py.result (Machine.target Apps.p036 1 [.i n])) := by
  rw [p036_checked, sound, Apps.triangular]
  change some (embed (if decide (n < 0) then .error "ValueError"
    else .ok ((n*(n+1)).fdiv 2))) = _
  by_cases h : n < 0 <;> simp [h, embed]

theorem triangular_recurrence (n : Nat) :
    (semantics p036Src [n+1]).map embed =
    some (.ok (.i ((n : Int)*(n+1)/2 + n+1))) := by
  rw [triangular_bridge, ← Apps.p036_preserves, Apps.triangular_successor]

theorem signum_bridge (n : Int) :
    (semantics p056Src [n]).map embed =
      some (Py.result (Machine.target Apps.p056 1 [.i n])) := by
  rw [p056_checked, sound, Apps.signum]
  change some (embed (if decide (n < 0) then .ok (-1)
    else if decide (n ≠ 0) then .ok 1 else .ok 0)) = _
  by_cases h : n < 0 <;> by_cases z : n = 0 <;> simp [h, z, embed]

theorem signum_range (n : Int) :
    ∃ k : Int, (semantics p056Src [n]).map embed = some (.ok (.i k)) ∧ -1 ≤ k ∧ k ≤ 1 := by
  obtain ⟨k, h, bounds⟩ := Apps.signum_range n
  exact ⟨k, by rw [signum_bridge, ← Apps.p056_preserves, h], bounds⟩

/-- The original Leanfran-generated terms also agree with this source semantics. -/
theorem finish_link (s d : Int) :
    semantics finishSrc [s,d] = some (.ok (Pure.finish s d)) := by
  rw [semantics, finish_parse]; rfl

theorem slack_link (d s t : Int) :
    semantics slackSrc [d,s,t] = some (.ok (Pure.slack d s t)) := by
  rw [semantics, slack_parse]; rfl

theorem distance_link (x y : Int) :
    semantics square_distanceSrc [x,y] = some (.ok (Pure.square_distance x y)) := by
  rw [semantics, square_distance_parse]; rfl

theorem distance_nonnegative (x y : Int) :
    ∃ z : Int, semantics square_distanceSrc [x,y] = some (.ok z) ∧ 0 ≤ z := by
  exact ⟨_, distance_link x y, by simpa [Pure.square_distance, Int.pow_succ] using Int.sq_nonneg (x-y)⟩

end PyLean.Text

