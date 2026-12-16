import PyLean.Runtime
open PyLean.Machine PyLean.Py
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

namespace PyLean.Apps

def p036 : Fn := routine ["position"] (fun _ =>
  (seq [(seq []), (branch (op "Lt" (varE "position") (lit (.i (0)))) (seq [(fail "ValueError")]) (seq [])), (ret (op "FloorDiv" (op "Mult" (varE "position") (op "Add" (varE "position") (lit (.i (1))))) (lit (.i (2)))))]))
theorem p036_preserves (depth : Nat) : source p036 depth = target p036 depth :=
  link p036 depth

def p053 : Fn := routine ["base", "exponent"] (fun recur =>
  (seq [(seq []), (ret (cond (varE "exponent") (op "Mult" (varE "base") (invoke recur [(varE "base"), (op "Sub" (varE "exponent") (lit (.i (1))))])) (lit (.i (1)))))]))
theorem p053_preserves (depth : Nat) : source p053 depth = target p053 depth :=
  link p053 depth

def p056 : Fn := routine ["num"] (fun _ =>
  (seq [(seq []), (branch (op "Lt" (varE "num") (lit (.i (0)))) (seq [(ret (call "neg" [(lit (.i (1)))]))]) (seq [])), (ret (cond (varE "num") (lit (.i (1))) (lit (.i (0)))))]))
theorem p056_preserves (depth : Nat) : source p056 depth = target p056 depth :=
  link p056 depth

def finish75 : Fn := routine ["start", "duration"] (fun _ =>
  (seq [(seq []), (assign ["end"] [(op "Add" (varE "start") (varE "duration"))]), (branch (cond (op "Gt" (varE "duration") (lit (.i (0)))) (op "LtE" (varE "end") (varE "start")) (op "Gt" (varE "duration") (lit (.i (0))))) (seq [(ret (call "math.nextafter" [(varE "start"), (lit (.f (Float.ofBits 9218868437227405312)))]))]) (seq [])), (ret (varE "end"))]))
theorem finish75_preserves (depth : Nat) : source finish75 depth = target finish75 depth :=
  link finish75 depth

def update : Fn := routine ["record", "increase"] (fun _ =>
  (seq [(assign ["alias"] [(varE "record")]), (mutate (varE "alias") (some (lit (.str "balance"))) (op "Add" (call "item" [(varE "alias"), (lit (.str "balance"))]) (varE "increase")) false), (ret (call "item" [(varE "record"), (lit (.str "balance"))]))]))
theorem update_preserves (depth : Nat) : source update depth = target update depth :=
  link update depth

def post : Fn := routine ["ledger", "amount"] (fun _ =>
  (seq [(assign ["alias"] [(varE "ledger")]), (mutate (varE "alias") (some (lit (.str "balance"))) (op "Add" (call "item" [(varE "alias"), (lit (.str "balance"))]) (varE "amount")) false), (branch (op "Lt" (varE "amount") (lit (.i (0)))) (seq [(fail "ValueError")]) (seq [])), (ret (call "item" [(varE "ledger"), (lit (.str "balance"))]))]))
theorem post_preserves (depth : Nat) : source post depth = target post depth :=
  link post depth

def visit : Fn := routine ["xs", "i"] (fun _ =>
  (seq [(assign ["alias"] [(varE "xs")]), (mutate (varE "alias") none (varE "i") false), (ret (call "item" [(varE "xs"), (varE "i")]))]))
theorem visit_preserves (depth : Nat) : source visit depth = target visit depth :=
  link visit depth

def floor : Fn := routine ["a", "b"] (fun _ =>
  (seq [(ret (call "vec" [(op "FloorDiv" (varE "a") (varE "b")), (op "Mod" (varE "a") (varE "b"))]))]))
theorem floor_preserves (depth : Nat) : source floor depth = target floor depth :=
  link floor depth

end PyLean.Apps
