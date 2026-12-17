import PyLean.Runtime
open PyLean.Machine PyLean.Py
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000


namespace PyLean.Synth

def bit (x : Bool) : Int := if x then 1 else 0

def series (base : Int) (delta : Int → Int) : Nat → Int
  | 0 => base
  | k+1 => series base delta k + delta k

theorem guarded (s : S) (guard body : E) (n : Int)
    (ha : active s = true) (hp : readE guard s = .ok (.b false))
    (h : body (store s "$cond" (.b false)) = .ok (.i n)) :
    result (eval (seq [branch guard (seq [fail "ValueError"]) (seq []), ret body]) s) = .ok (.i n) := by
  have e : eval (branch guard (seq [fail "ValueError"]) (seq [])) s =
      store s "$cond" (.b false) := by
    simp only [branch, eval, ha, ↓reduceIte, step, hp]
    simp [active] at ha
    simp [seq, eval, store, active, ha]
    rfl
  have hs : active (store s "$cond" (.b false)) = true := ha
  change result (eval (ret body) (eval (branch guard (seq [fail "ValueError"]) (seq [])) s)) = _
  rw [e]
  simp only [ret, step, eval, hs, ↓reduceIte, h]
  rfl

theorem floor_step (x y d : Int) (h : y = x + 2*d) :
    y.fdiv 2 = x.fdiv 2 + d := by
  simp [Int.fdiv_eq_ediv_of_nonneg]
  omega


def p015 : Fn := routine ["a", "b"] (fun recur =>
  (seq [(seq []), (branch (op "Eq" (varE "b") (lit (.i (0)))) (seq [(ret (lit (.i (1))))]) (seq [])), (assign ["half"] [(invoke recur [(varE "a"), (op "FloorDiv" (varE "b") (lit (.i (2))))])]), (branch (op "Eq" (op "Mod" (varE "b") (lit (.i (2)))) (lit (.i (0)))) (seq [(ret (op "Mult" (varE "half") (varE "half")))]) (seq [(ret (op "Mult" (op "Mult" (varE "a") (varE "half")) (varE "half")))]))]))
theorem p015_preserves (depth : Nat) : source p015 depth = target p015 depth :=
  link p015 depth
def p032 : Fn := routine ["input_1", "input_2"] (fun _ =>
  (seq [(seq []), (ret (call "int" [(cond (op "Eq" (varE "input_1") (lit (.i (1)))) (op "Eq" (varE "input_2") (lit (.i (0)))) (op "Eq" (varE "input_1") (lit (.i (1)))))]))]))
theorem p032_preserves (depth : Nat) : source p032 depth = target p032 depth :=
  link p032 depth

theorem p032_polynomial (x y : Bool) :
    result (source p032 1 [.i (bit x), .i (bit y)]) = .ok (.i ((bit x) + (-1) * (bit x) * (bit y))) := by
  cases x <;> cases y <;> rfl

theorem p032_spec (x y : Bool) :
    result (target p032 1 [.i (bit x), .i (bit y)]) = .ok (.i (bit (x && !y))) := by
  rw [← p032_preserves, p032_polynomial]
  cases x <;> cases y <;> rfl

def p036 : Fn := routine ["position"] (fun _ =>
  (seq [(seq []), (branch (op "Lt" (varE "position") (lit (.i (0)))) (seq [(fail "ValueError")]) (seq [])), (ret (op "FloorDiv" (op "Mult" (varE "position") (op "Add" (varE "position") (lit (.i (1))))) (lit (.i (2)))))]))
theorem p036_preserves (depth : Nat) : source p036 depth = target p036 depth :=
  link p036 depth

private def p036_top (position : Int) : Int := (position * (position + 1))

private theorem p036_read (position : Int) (ok : position ≥ 0) :
    result (source p036 1 [.i position]) = .ok (.i ((p036_top position).fdiv 2)) := by
  have hg : readE (op "Lt" (varE "position") (lit (.i (0)))) (enter ["position"] [.i position]) = .ok (.b false) := by
    change Except.ok (V.b (decide (position < 0))) = _
    rw [decide_eq_false (show ¬(position < 0) by omega)]
  exact guarded (enter ["position"] [.i position]) (op "Lt" (varE "position") (lit (.i (0)))) (op "FloorDiv" (op "Mult" (varE "position") (op "Add" (varE "position") (lit (.i (1))))) (lit (.i (2))))
      ((p036_top position).fdiv 2) rfl hg rfl

private theorem p036_invariant  (m : Nat) :
    (p036_top (↑m+0)).fdiv 2 = series (0) (fun k => (1) + k) m := by
  induction m with
  | zero =>
    simp [series, p036_top, Int.fdiv_eq_ediv_of_nonneg]
  | succ m ih =>
    rw [series, ← ih]
    apply floor_step
    simp only [p036_top, Int.natCast_succ]
    grind

theorem p036_spec  (m : Nat) :
    result (target p036 1 [.i (↑m+0)]) =
      .ok (.i (series (0) (fun k => k+1) m)) := by
  have base_ok : (0 : Int) = 0 := by grind
  have step_ok : (fun k : Int => (1) + k) = (fun k => k+1) := by
    funext k
    grind
  rw [← p036_preserves, p036_read (↑m+0) (by omega), p036_invariant, base_ok, step_ok]

def p046 : Fn := routine ["input_1", "input_2"] (fun _ =>
  (seq [(seq []), (ret (op "Mod" (call "count" [(call "vec" [(varE "input_1"), (varE "input_2")]), (lit (.i (0)))]) (lit (.i (2)))))]))
theorem p046_preserves (depth : Nat) : source p046 depth = target p046 depth :=
  link p046 depth

theorem p046_polynomial (x y : Bool) :
    result (source p046 1 [.i (bit x), .i (bit y)]) = .ok (.i ((bit x) + (bit y) + (-2) * (bit x) * (bit y))) := by
  cases x <;> cases y <;> rfl

theorem p046_spec (x y : Bool) :
    result (target p046 1 [.i (bit x), .i (bit y)]) = .ok (.i (bit (x != y))) := by
  rw [← p046_preserves, p046_polynomial]
  cases x <;> cases y <;> rfl

def p049 : Fn := routine ["input_1", "input_2"] (fun _ =>
  (seq [(seq []), (ret (call "int" [(cond (op "Eq" (varE "input_1") (varE "input_2")) (op "Eq" (varE "input_2") (lit (.i (0)))) (lit (.b false)))]))]))
theorem p049_preserves (depth : Nat) : source p049 depth = target p049 depth :=
  link p049 depth

theorem p049_polynomial (x y : Bool) :
    result (source p049 1 [.i (bit x), .i (bit y)]) = .ok (.i ((1) + (-1) * (bit x) + (-1) * (bit y) + (bit x) * (bit y))) := by
  cases x <;> cases y <;> rfl

theorem p049_spec (x y : Bool) :
    result (target p049 1 [.i (bit x), .i (bit y)]) = .ok (.i (bit (!(x || y)))) := by
  rw [← p049_preserves, p049_polynomial]
  cases x <;> cases y <;> rfl

def p058 : Fn := routine ["input_1", "input_2"] (fun _ =>
  (seq [(seq []), (ret (call "int" [(op "NotEq" (call "count" [(call "vec" [(varE "input_1"), (varE "input_2")]), (lit (.i (1)))]) (lit (.i (0))))]))]))
theorem p058_preserves (depth : Nat) : source p058 depth = target p058 depth :=
  link p058 depth

theorem p058_polynomial (x y : Bool) :
    result (source p058 1 [.i (bit x), .i (bit y)]) = .ok (.i ((bit x) + (bit y) + (-1) * (bit x) * (bit y))) := by
  cases x <;> cases y <;> rfl

theorem p058_spec (x y : Bool) :
    result (target p058 1 [.i (bit x), .i (bit y)]) = .ok (.i (bit (x || y))) := by
  rw [← p058_preserves, p058_polynomial]
  cases x <;> cases y <;> rfl

def p068 : Fn := routine ["input_1", "input_2"] (fun _ =>
  (seq [(seq []), (ret (call "int" [(call "not" [(cond (varE "input_1") (varE "input_2") (varE "input_1"))])]))]))
theorem p068_preserves (depth : Nat) : source p068 depth = target p068 depth :=
  link p068 depth

theorem p068_polynomial (x y : Bool) :
    result (source p068 1 [.i (bit x), .i (bit y)]) = .ok (.i ((1) + (-1) * (bit x) * (bit y))) := by
  cases x <;> cases y <;> rfl

theorem p068_spec (x y : Bool) :
    result (target p068 1 [.i (bit x), .i (bit y)]) = .ok (.i (bit (!(x && y)))) := by
  rw [← p068_preserves, p068_polynomial]
  cases x <;> cases y <;> rfl

def p082 : Fn := routine ["num", "sides"] (fun _ =>
  (seq [(seq []), (branch (cond (op "Lt" (varE "num") (lit (.i (0)))) (op "Lt" (varE "num") (lit (.i (0)))) (op "Lt" (varE "sides") (lit (.i (3))))) (seq [(fail "ValueError")]) (seq [])), (ret (op "FloorDiv" (op "Sub" (op "Mult" (op "Sub" (varE "sides") (lit (.i (2)))) (op "Pow" (varE "num") (lit (.i (2))))) (op "Mult" (op "Sub" (varE "sides") (lit (.i (4)))) (varE "num"))) (lit (.i (2)))))]))
theorem p082_preserves (depth : Nat) : source p082 depth = target p082 depth :=
  link p082 depth

private def p082_top (num sides : Int) : Int := (((sides - 2) * (num ^ 2)) - ((sides - 4) * num))

private theorem p082_read (num sides : Int) (ok : num ≥ 0) (sides_ok : sides ≥ 3) :
    result (source p082 1 [.i num, .i sides]) = .ok (.i ((p082_top num sides).fdiv 2)) := by
  have hg : readE (cond (op "Lt" (varE "num") (lit (.i (0)))) (op "Lt" (varE "num") (lit (.i (0)))) (op "Lt" (varE "sides") (lit (.i (3))))) (enter ["num", "sides"] [.i num, .i sides]) = .ok (.b false) := by
    have hp : readE (op "Lt" (varE "num") (lit (.i (0)))) (enter ["num", "sides"] [.i num, .i sides]) = .ok (.b (decide (num < 0))) := rfl
    have hq : readE (op "Lt" (varE "sides") (lit (.i (3)))) (enter ["num", "sides"] [.i num, .i sides]) = .ok (.b (decide (sides < 3))) := rfl
    simp only [decide_eq_false (show ¬(num < 0) by omega)] at hp
    simp only [decide_eq_false (show ¬(sides < 3) by omega)] at hq
    change (Py.cond (op "Lt" (varE "num") (lit (.i (0)))) (op "Lt" (varE "num") (lit (.i (0)))) (op "Lt" (varE "sides") (lit (.i (3)))) (enter ["num", "sides"] [.i num, .i sides])).map (resolve (enter ["num", "sides"] [.i num, .i sides])) = _
    unfold Py.cond
    rw [hp]
    exact hq
  exact guarded (enter ["num", "sides"] [.i num, .i sides]) (cond (op "Lt" (varE "num") (lit (.i (0)))) (op "Lt" (varE "num") (lit (.i (0)))) (op "Lt" (varE "sides") (lit (.i (3))))) (op "FloorDiv" (op "Sub" (op "Mult" (op "Sub" (varE "sides") (lit (.i (2)))) (op "Pow" (varE "num") (lit (.i (2))))) (op "Mult" (op "Sub" (varE "sides") (lit (.i (4)))) (varE "num"))) (lit (.i (2))))
      ((p082_top num sides).fdiv 2) rfl hg rfl

private theorem p082_invariant (sides : Int) (m : Nat) :
    (p082_top (↑m+0) sides).fdiv 2 = series (0) (fun k => (1) + (-2) * k + k * sides) m := by
  induction m with
  | zero =>
    simp [series, p082_top, Int.fdiv_eq_ediv_of_nonneg]
  | succ m ih =>
    rw [series, ← ih]
    apply floor_step
    simp only [p082_top, Int.natCast_succ]
    grind

theorem p082_spec (sides : Int) (m : Nat) (sides_ok : sides ≥ 3) :
    result (target p082 1 [.i (↑m+0), .i sides]) =
      .ok (.i (series (0) (fun k => (sides-2)*k+1) m)) := by
  have base_ok : (0 : Int) = 0 := by grind
  have step_ok : (fun k : Int => (1) + (-2) * k + k * sides) = (fun k => (sides-2)*k+1) := by
    funext k
    grind
  rw [← p082_preserves, p082_read (↑m+0) sides (by omega) sides_ok, p082_invariant, base_ok, step_ok]

def p090 : Fn := routine ["a", "d", "n"] (fun _ =>
  (seq [(seq []), (branch (op "LtE" (varE "n") (lit (.i (0)))) (seq [(fail "ValueError")]) (seq [])), (ret (op "FloorDiv" (op "Mult" (varE "n") (op "Add" (op "Mult" (lit (.i (2))) (varE "a")) (op "Mult" (op "Sub" (varE "n") (lit (.i (1)))) (varE "d")))) (lit (.i (2)))))]))
theorem p090_preserves (depth : Nat) : source p090 depth = target p090 depth :=
  link p090 depth

private def p090_top (a d n : Int) : Int := (n * ((2 * a) + ((n - 1) * d)))

private theorem p090_read (a d n : Int) (ok : n > 0) :
    result (source p090 1 [.i a, .i d, .i n]) = .ok (.i ((p090_top a d n).fdiv 2)) := by
  have hg : readE (op "LtE" (varE "n") (lit (.i (0)))) (enter ["a", "d", "n"] [.i a, .i d, .i n]) = .ok (.b false) := by
    change Except.ok (V.b (decide (n ≤ 0))) = _
    rw [decide_eq_false (show ¬(n ≤ 0) by omega)]
  exact guarded (enter ["a", "d", "n"] [.i a, .i d, .i n]) (op "LtE" (varE "n") (lit (.i (0)))) (op "FloorDiv" (op "Mult" (varE "n") (op "Add" (op "Mult" (lit (.i (2))) (varE "a")) (op "Mult" (op "Sub" (varE "n") (lit (.i (1)))) (varE "d")))) (lit (.i (2))))
      ((p090_top a d n).fdiv 2) rfl hg rfl

private theorem p090_invariant (a d : Int) (m : Nat) :
    (p090_top a d (↑m+1)).fdiv 2 = series (a) (fun k => a + d + k * d) m := by
  induction m with
  | zero =>
    simp [series, p090_top, Int.fdiv_eq_ediv_of_nonneg]
  | succ m ih =>
    rw [series, ← ih]
    apply floor_step
    simp only [p090_top, Int.natCast_succ]
    grind

theorem p090_spec (a d : Int) (m : Nat) :
    result (target p090 1 [.i a, .i d, .i (↑m+1)]) =
      .ok (.i (series (a) (fun k => a+(k+1)*d) m)) := by
  have base_ok : (a : Int) = a := by grind
  have step_ok : (fun k : Int => a + d + k * d) = (fun k => a+(k+1)*d) := by
    funext k
    grind
  rw [← p090_preserves, p090_read a d (↑m+1) (by omega), p090_invariant, base_ok, step_ok]

end PyLean.Synth
