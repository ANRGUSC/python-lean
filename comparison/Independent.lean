import Init
/- Hand translation of the five selected Python functions. The executable
   adapters represent exception classes, without messages or tracebacks. -/
namespace Independent

inductive Error where
  | valueError | recursionError | typeError
  deriving Repr

def triangular (position : Int) : Except Error Int :=
  if position < 0 then .error .valueError
  else .ok (position * (position + 1) / 2)

theorem triangular_negative (k : Int) (hk : k < 0) :
    triangular k = .error .valueError := by
  simp [triangular, hk]

theorem triangular_succ (n : Nat) :
    triangular ((n : Int) + 1) =
      .ok ((n : Int) * (n + 1) / 2 + n + 1) := by
  unfold triangular
  rw [ite_eq_right (by omega)]
  congr 1
  rw [Int.add_mul, Int.one_mul, Int.mul_add, Int.mul_one]
  omega

-- The Python conditional on exponent tests nonzero. In the natural
-- domain the successor pattern supplies the decremented recursive argument.
def power (base : Int) : Nat → Int
  | 0 => 1
  | n + 1 => base * power base n

theorem power_eq (a : Int) (n : Nat) : power a n = a ^ n := by
  induction n with
  | zero => simp [power]
  | succ n ih => rw [power, ih, Int.pow_succ']

-- A separate finite-stack interpretation accepts negative exponents too.
def stackPower (base : Int) (exponent : Int) : Nat → Except Error Int
  | 0 => .error .recursionError
  | fuel + 1 =>
    if exponent ≠ 0 then
      match stackPower base (exponent - 1) fuel with
      | .ok y => .ok (base * y)
      | .error e => .error e
    else .ok 1

theorem stackPower_negative (a k : Int) (fuel : Nat) (h : k < 0) :
    stackPower a k fuel = .error .recursionError := by
  induction fuel generalizing k with
  | zero => rfl
  | succ fuel ih =>
    rw [stackPower, ite_eq_left (by omega), ih (k - 1) (by omega)]

theorem stackPower_agrees (a : Int) (n fuel : Nat) (h : n < fuel) :
    stackPower a n fuel = .ok (power a n) := by
  induction n generalizing fuel with
  | zero => cases fuel <;> first | omega | simp [stackPower, power]
  | succ n ih =>
    cases fuel with
    | zero => omega
    | succ fuel =>
      rw [stackPower, ite_eq_left (by omega), show ((n.succ : Nat) : Int) - 1 = (n : Int) by omega,
        ih fuel (by omega), power]

def signum (num : Int) : Int :=
  if num < 0 then -1 else if num ≠ 0 then 1 else 0

theorem signum_range (k : Int) : -1 ≤ signum k ∧ signum k ≤ 1 := by
  unfold signum
  split <;> try split
  all_goals omega

-- Mask 1 clears all but the low bit, including on negative Python integers.
-- Preserve the original type rejection before applying the mask.
inductive Input where
  | integer (k : Int)
  | boolean (b : Bool)
  | other

def isEven : Input → Except Error Bool
  | .integer number => .ok ((BitVec.ofInt 1 number &&& 1) == 0)
  | _ => .error .typeError

theorem even_periodic (k : Int) :
    isEven (.integer (k + 2)) = isEven (.integer k) := by
  have hb : BitVec.ofInt 1 (k + 2) = BitVec.ofInt 1 k := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_ofInt, BitVec.toNat_ofInt]
    change ((k + 2) % 2).toNat = (k % 2).toNat
    omega
  simp only [isEven, hb]

-- The loop requires a positive divisor. Its nonzero remainder is the
-- next positive divisor and strictly decreases.
def gcdLoop (a b : Nat) (_hb : 0 < b) : Nat :=
  if h : a % b ≠ 0 then gcdLoop b (a % b) (Nat.pos_of_ne_zero h)
  else b
termination_by b
decreasing_by exact Nat.mod_lt a _hb

def gcd (a b : Nat) (ha : 0 < a) (hb : 0 < b) : Nat :=
  if a < b then gcdLoop b a ha else gcdLoop a b hb

theorem gcdLoop_eq (a b : Nat) (hb : 0 < b) :
    gcdLoop a b hb = Nat.gcd a b := by
  rw [gcdLoop, Nat.gcd_comm a b, Nat.gcd_rec b a]
  split
  next h =>
    rw [gcdLoop_eq b (a % b) (Nat.pos_of_ne_zero h), Nat.gcd_comm b (a % b)]
  next h => simp [show a % b = 0 by omega]
termination_by b
decreasing_by exact Nat.mod_lt a hb

theorem gcd_eq (a b : Nat) (ha : 0 < a) (hb : 0 < b) :
    gcd a b ha hb = Nat.gcd a b := by
  unfold gcd
  split
  · rw [gcdLoop_eq, Nat.gcd_comm]
  · rw [gcdLoop_eq]

end Independent
