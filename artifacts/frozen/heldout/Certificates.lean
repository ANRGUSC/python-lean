import PyLean.Runtime
open PyLean.Machine PyLean.Py
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
-- dynamic_programming/largest_divisible_subset.py :: largest_divisible_subset
def p100 : Fn := routine ["items"] (fun _ =>
  (seq [(seq []), (assign ["items"] [(call "sorted" [(varE "items")])]), (assign ["number_of_items"] [(call "len" [(varE "items")])]), (assign ["memo"] [(op "Mult" (call "vec" [(lit (.i (1)))]) (varE "number_of_items"))]), (assign ["hash_array"] [(call "list" [(call "range" [(varE "number_of_items")])])]), (each 1024 "$38.4" "item" (varE "items") (seq [(assign ["i"] [varE "$38.4index"]), (seq [(each 1024 "$39.8" "prev_index" (call "range" [(varE "i")]) (seq [(branch (cond (op "Eq" (cond (op "NotEq" (call "item" [(varE "items"), (varE "prev_index")]) (lit (.i (0)))) (op "Mod" (varE "item") (call "item" [(varE "items"), (varE "prev_index")])) (op "NotEq" (call "item" [(varE "items"), (varE "prev_index")]) (lit (.i (0))))) (lit (.i (0)))) (op "Gt" (op "Add" (lit (.i (1))) (call "item" [(varE "memo"), (varE "prev_index")])) (call "item" [(varE "memo"), (varE "i")])) (op "Eq" (cond (op "NotEq" (call "item" [(varE "items"), (varE "prev_index")]) (lit (.i (0)))) (op "Mod" (varE "item") (call "item" [(varE "items"), (varE "prev_index")])) (op "NotEq" (call "item" [(varE "items"), (varE "prev_index")]) (lit (.i (0))))) (lit (.i (0))))) (seq [(mutate (varE "memo") (some (varE "i")) (op "Add" (lit (.i (1))) (call "item" [(varE "memo"), (varE "prev_index")])) false), (mutate (varE "hash_array") (some (varE "i")) (varE "prev_index") false)]) (seq []))]))])])), (assign ["ans"] [(call "neg" [(lit (.i (1)))])]), (assign ["last_index"] [(call "neg" [(lit (.i (1)))])]), (each 1024 "$50.4" "memo_item" (varE "memo") (seq [(assign ["i"] [varE "$50.4index"]), (seq [(branch (op "Gt" (varE "memo_item") (varE "ans")) (seq [(assign ["ans"] [(varE "memo_item")]), (assign ["last_index"] [(varE "i")])]) (seq []))])])), (branch (op "Eq" (varE "last_index") (call "neg" [(lit (.i (1)))])) (seq [(ret (call "vec" []))]) (seq [])), (assign ["result"] [(call "vec" [(call "item" [(varE "items"), (varE "last_index")])])]), (loop 1024 "$59.4" (op "NotEq" (call "item" [(varE "hash_array"), (varE "last_index")]) (varE "last_index")) (seq [(assign ["last_index"] [(call "item" [(varE "hash_array"), (varE "last_index")])]), (mutate (varE "result") none (call "item" [(varE "items"), (varE "last_index")]) false)])), (ret (varE "result"))]))
theorem p100_preserves (depth : Nat) : source p100 depth = target p100 depth :=
  link p100 depth
#print axioms p100_preserves

-- maths/two_pointer.py :: two_pointer
def p101 : Fn := routine ["nums", "target"] (fun _ =>
  (seq [(seq []), (assign ["i"] [(lit (.i (0)))]), (assign ["j"] [(op "Sub" (call "len" [(varE "nums")]) (lit (.i (1))))]), (loop 1024 "$46.4" (op "Lt" (varE "i") (varE "j")) (seq [(branch (op "Eq" (op "Add" (call "item" [(varE "nums"), (varE "i")]) (call "item" [(varE "nums"), (varE "j")])) (varE "target")) (seq [(ret (call "vec" [(varE "i"), (varE "j")]))]) (seq [(branch (op "Lt" (op "Add" (call "item" [(varE "nums"), (varE "i")]) (call "item" [(varE "nums"), (varE "j")])) (varE "target")) (seq [(assign ["i"] [(op "Add" (varE "i") (lit (.i (1))))])]) (seq [(assign ["j"] [(op "Sub" (varE "j") (lit (.i (1))))])]))]))])), (ret (call "vec" []))]))
theorem p101_preserves (depth : Nat) : source p101 depth = target p101 depth :=
  link p101 depth
#print axioms p101_preserves

-- bit_manipulation/count_1s_brian_kernighan_method.py :: get_1s_count
def p102 : Fn := routine ["number"] (fun _ =>
  (seq [(seq []), (branch (cond (call "not" [(call "isinstance" [(varE "number"),(lit (.str "int"))])]) (call "not" [(call "isinstance" [(varE "number"),(lit (.str "int"))])]) (op "Lt" (varE "number") (lit (.i (0))))) (seq [(fail "ValueError")]) (seq [])), (assign ["count"] [(lit (.i (0)))]), (loop 1024 "$34.4" (varE "number") (seq [(assign ["number"] [(op "BitAnd" (varE "number") (op "Sub" (varE "number") (lit (.i (1)))))]), (assign ["count"] [(op "Add" (varE "count") (lit (.i (1))))])])), (ret (varE "count"))]))
theorem p102_preserves (depth : Nat) : source p102 depth = target p102 depth :=
  link p102 depth
#print axioms p102_preserves

-- maths/next_prime_number.py :: next_prime
def p103Dep : Fn := routine ["number"] (fun _ =>
  (seq [(seq []), (branch (op "LtE" (varE "number") (lit (.i (1)))) (seq [(ret (lit (.b false)))]) (seq [])), (branch (op "LtE" (varE "number") (lit (.i (3)))) (seq [(ret (lit (.b true)))]) (seq [])), (branch (cond (op "Eq" (op "Mod" (varE "number") (lit (.i (2)))) (lit (.i (0)))) (op "Eq" (op "Mod" (varE "number") (lit (.i (2)))) (lit (.i (0)))) (op "Eq" (op "Mod" (varE "number") (lit (.i (3)))) (lit (.i (0))))) (seq [(ret (lit (.b false)))]) (seq [])), (assign ["factor"] [(lit (.i (5)))]), (loop 1024 "$40.4" (op "LtE" (op "Mult" (varE "factor") (varE "factor")) (varE "number")) (seq [(branch (cond (op "Eq" (op "Mod" (varE "number") (varE "factor")) (lit (.i (0)))) (op "Eq" (op "Mod" (varE "number") (varE "factor")) (lit (.i (0)))) (op "Eq" (op "Mod" (varE "number") (op "Add" (varE "factor") (lit (.i (2))))) (lit (.i (0))))) (seq [(ret (lit (.b false)))]) (seq [])), (assign ["factor"] [(op "Add" (varE "factor") (lit (.i (6))))])])), (ret (lit (.b true)))]))
theorem p103Dep_preserves (depth : Nat) : source p103Dep depth = target p103Dep depth :=
  link p103Dep depth
#print axioms p103Dep_preserves
def p103With (dependency : List V → S) : Fn :=
  routine ["number"] (fun _ => (seq [(seq []), (branch (call "not" [(call "isinstance" [(varE "number"),(lit (.str "int"))])]) (seq [(fail "ValueError")]) (seq [])), (assign ["candidate"] [(op "Add" (varE "number") (lit (.i (1))))]), (loop 1024 "$66.4" (call "not" [(readOnly dependency [(varE "candidate")])]) (seq [(assign ["candidate"] [(op "Add" (varE "candidate") (lit (.i (1))))])])), (ret (varE "candidate"))]))
def p103 := p103With (target p103Dep 128)
theorem p103_preserves (depth : Nat) :
    source (p103With (source p103Dep 128)) depth = target p103 depth :=
  linked p103Dep p103With 128 depth
#print axioms p103_preserves

-- physics/doppler_frequency.py :: doppler_effect
def p104 : Fn := routine ["org_freq", "wave_vel", "obs_vel", "src_vel"] (fun _ =>
  (seq [(seq []), (branch (op "Eq" (varE "wave_vel") (varE "src_vel")) (seq [(fail "ZeroDivisionError")]) (seq [])), (assign ["doppler_freq"] [(op "Div" (op "Mult" (varE "org_freq") (op "Add" (varE "wave_vel") (varE "obs_vel"))) (op "Sub" (varE "wave_vel") (varE "src_vel")))]), (branch (op "LtE" (varE "doppler_freq") (lit (.i (0)))) (seq [(fail "ValueError")]) (seq [])), (ret (varE "doppler_freq"))]))
theorem p104_preserves (depth : Nat) : source p104 depth = target p104 depth :=
  link p104 depth
#print axioms p104_preserves

-- bit_manipulation/highest_set_bit.py :: get_highest_set_bit_position
def p105 : Fn := routine ["number"] (fun _ =>
  (seq [(seq []), (branch (call "not" [(call "isinstance" [(varE "number"),(lit (.str "int"))])]) (seq [(fail "TypeError")]) (seq [])), (assign ["position"] [(lit (.i (0)))]), (loop 1024 "$24.4" (varE "number") (seq [(assign ["position"] [(op "Add" (varE "position") (lit (.i (1))))]), (assign ["number"] [(op "RShift" (varE "number") (lit (.i (1))))])])), (ret (varE "position"))]))
theorem p105_preserves (depth : Nat) : source p105 depth = target p105 depth :=
  link p105 depth
#print axioms p105_preserves

-- maths/is_int_palindrome.py :: is_int_palindrome
def p108 : Fn := routine ["num"] (fun _ =>
  (seq [(seq []), (branch (op "Lt" (varE "num") (lit (.i (0)))) (seq [(ret (lit (.b false)))]) (seq [])), (assign ["num_copy"] [(varE "num")]), (assign ["rev_num"] [(lit (.i (0)))]), (loop 1024 "$24.4" (op "Gt" (varE "num") (lit (.i (0)))) (seq [(assign ["rev_num"] [(op "Add" (op "Mult" (varE "rev_num") (lit (.i (10)))) (op "Mod" (varE "num") (lit (.i (10)))))]), (assign ["num"] [(op "FloorDiv" (varE "num") (lit (.i (10))))])])), (ret (op "Eq" (varE "num_copy") (varE "rev_num")))]))
theorem p108_preserves (depth : Nat) : source p108 depth = target p108 depth :=
  link p108 depth
#print axioms p108_preserves

-- physics/lens_formulae.py :: focal_length_of_lens
def p109 : Fn := routine ["object_distance_from_lens", "image_distance_from_lens"] (fun _ =>
  (seq [(seq []), (branch (cond (op "Eq" (varE "object_distance_from_lens") (lit (.i (0)))) (op "Eq" (varE "object_distance_from_lens") (lit (.i (0)))) (op "Eq" (varE "image_distance_from_lens") (lit (.i (0))))) (seq [(fail "ValueError")]) (seq [])), (assign ["focal_length"] [(op "Div" (lit (.i (1))) (op "Sub" (op "Div" (lit (.i (1))) (varE "image_distance_from_lens")) (op "Div" (lit (.i (1))) (varE "object_distance_from_lens"))))]), (ret (varE "focal_length"))]))
theorem p109_preserves (depth : Nat) : source p109 depth = target p109 depth :=
  link p109 depth
#print axioms p109_preserves

-- boolean_algebra/multiplexer.py :: mux
def p111 : Fn := routine ["input0", "input1", "select"] (fun _ =>
  (seq [(seq []), (branch (comprehension "all" "i" (call "vec" [(varE "input0"), (varE "input1"), (varE "select")]) (op "In" (varE "i") (call "vec" [(lit (.i (0))), (lit (.i (1)))]))) (seq [(ret (cond (varE "select") (varE "input1") (varE "input0")))]) (seq [])), (fail "ValueError")]))
theorem p111_preserves (depth : Nat) : source p111 depth = target p111 depth :=
  link p111 depth
#print axioms p111_preserves

-- physics/relativistic_velocity_summation.py :: relativistic_velocity_summation
def p112 : Fn := routine ["object_velocity", "frame_velocity"] (fun _ =>
  (seq [(seq []), (branch (cond (op "Gt" (varE "object_velocity") (lit (.i (299792458)))) (op "Gt" (varE "object_velocity") (lit (.i (299792458)))) (cond (op "GtE" (varE "frame_velocity") (lit (.i (299792458)))) (op "GtE" (varE "frame_velocity") (lit (.i (299792458)))) (cond (op "Lt" (varE "object_velocity") (call "neg" [(lit (.i (299792458)))])) (op "Lt" (varE "object_velocity") (call "neg" [(lit (.i (299792458)))])) (op "LtE" (varE "frame_velocity") (call "neg" [(lit (.i (299792458)))]))))) (seq [(fail "ValueError")]) (seq [])), (assign ["numerator"] [(op "Add" (varE "object_velocity") (varE "frame_velocity"))]), (assign ["denominator"] [(op "Add" (lit (.i (1))) (op "Div" (op "Mult" (varE "object_velocity") (varE "frame_velocity")) (op "Pow" (lit (.i (299792458))) (lit (.i (2))))))]), (ret (op "Div" (varE "numerator") (varE "denominator")))]))
theorem p112_preserves (depth : Nat) : source p112 depth = target p112 depth :=
  link p112 depth
#print axioms p112_preserves

-- searches/ternary_search.py :: rec_ternary_search
def p119Dep : Fn := routine ["left", "right", "array", "target"] (fun _ =>
  (seq [(seq []), (each 1024 "$56.4" "i" (call "range" [(varE "left"), (varE "right")]) (seq [(branch (op "Eq" (call "item" [(varE "array"), (varE "i")]) (varE "target")) (seq [(ret (varE "i"))]) (seq []))])), (ret (call "neg" [(lit (.i (1)))]))]))
theorem p119Dep_preserves (depth : Nat) : source p119Dep depth = target p119Dep depth :=
  link p119Dep depth
#print axioms p119Dep_preserves
def p119With (dependency : List V → S) : Fn :=
  routine ["left", "right", "array", "target"] (fun recur => (seq [(seq []), (branch (op "Lt" (varE "left") (varE "right")) (seq [(branch (op "Lt" (op "Sub" (varE "right") (varE "left")) (lit (.i (10)))) (seq [(ret (readOnly dependency [(varE "left"), (varE "right"), (varE "array"), (varE "target")]))]) (seq [])), (assign ["one_third"] [(op "Add" (varE "left") (op "FloorDiv" (op "Sub" (varE "right") (varE "left")) (lit (.i (3)))))]), (assign ["two_third"] [(op "Sub" (varE "right") (op "FloorDiv" (op "Sub" (varE "right") (varE "left")) (lit (.i (3)))))]), (branch (op "Eq" (call "item" [(varE "array"), (varE "one_third")]) (varE "target")) (seq [(ret (varE "one_third"))]) (seq [(branch (op "Eq" (call "item" [(varE "array"), (varE "two_third")]) (varE "target")) (seq [(ret (varE "two_third"))]) (seq [(branch (op "Lt" (varE "target") (call "item" [(varE "array"), (varE "one_third")])) (seq [(ret (invoke recur [(varE "left"), (varE "one_third"), (varE "array"), (varE "target")]))]) (seq [(branch (op "Lt" (call "item" [(varE "array"), (varE "two_third")]) (varE "target")) (seq [(ret (invoke recur [(op "Add" (varE "two_third") (lit (.i (1)))), (varE "right"), (varE "array"), (varE "target")]))]) (seq [(ret (invoke recur [(op "Add" (varE "one_third") (lit (.i (1)))), (varE "two_third"), (varE "array"), (varE "target")]))]))]))]))]))]) (seq [(ret (call "neg" [(lit (.i (1)))]))]))]))
def p119 := p119With (target p119Dep 128)
theorem p119_preserves (depth : Nat) :
    source (p119With (source p119Dep 128)) depth = target p119 depth :=
  linked p119Dep p119With 128 depth
#print axioms p119_preserves

#eval IO.println ("@p100.0 " ++ display (target p100 128 [.vec [1, 16, 7, 8, 4]]))
#eval IO.println ("@p100.1 " ++ display (target p100 128 [.vec [1, 2, 3]]))
#eval IO.println ("@p100.2 " ++ display (target p100 128 [.vec [-1, -2, -3]]))
#eval IO.println ("@p100.3 " ++ display (target p100 128 [.vec [1, 2, 4, 8]]))
#eval IO.println ("@p100.4 " ++ display (target p100 128 [.vec [1, 1, 1]]))
#eval IO.println ("@p100.5 " ++ display (target p100 128 [.vec [0, 0, 0]]))
#eval IO.println ("@p100.6 " ++ display (target p100 128 [.vec [-1, -1, -1]]))
#eval IO.println ("@p100.7 " ++ display (target p100 128 [.vec []]))

#eval IO.println ("@p101.0 " ++ display (target p101 128 [.vec [2, 7, 11, 15], .i (9)]))
#eval IO.println ("@p101.1 " ++ display (target p101 128 [.vec [2, 7, 11, 15], .i (17)]))
#eval IO.println ("@p101.2 " ++ display (target p101 128 [.vec [2, 7, 11, 15], .i (18)]))
#eval IO.println ("@p101.3 " ++ display (target p101 128 [.vec [2, 7, 11, 15], .i (26)]))
#eval IO.println ("@p101.4 " ++ display (target p101 128 [.vec [1, 3, 3], .i (6)]))
#eval IO.println ("@p101.5 " ++ display (target p101 128 [.vec [2, 7, 11, 15], .i (8)]))
#eval IO.println ("@p101.6 " ++ display (target p101 128 [.vec [1, 2, 3], .i (6)]))

#eval IO.println ("@p102.0 " ++ display (target p102 128 [.i (25)]))
#eval IO.println ("@p102.1 " ++ display (target p102 128 [.i (37)]))
#eval IO.println ("@p102.2 " ++ display (target p102 128 [.i (21)]))
#eval IO.println ("@p102.3 " ++ display (target p102 128 [.i (58)]))
#eval IO.println ("@p102.4 " ++ display (target p102 128 [.i (0)]))
#eval IO.println ("@p102.5 " ++ display (target p102 128 [.i (256)]))
#eval IO.println ("@p102.6 " ++ display (target p102 128 [.i (-1)]))
#eval IO.println ("@p102.7 " ++ display (target p102 128 [.f (Float.ofBits 4605380978949069210)]))

#eval IO.println ("@p103.0 " ++ display (target p103 128 [.i (2)]))
#eval IO.println ("@p103.1 " ++ display (target p103 128 [.i (7)]))
#eval IO.println ("@p103.2 " ++ display (target p103 128 [.i (14)]))
#eval IO.println ("@p103.3 " ++ display (target p103 128 [.i (0)]))
#eval IO.println ("@p103.4 " ++ display (target p103 128 [.i (-10)]))

#eval IO.println ("@p104.0 " ++ display (target p104 128 [.i (100), .i (330), .i (10), .i (0)]))
#eval IO.println ("@p104.1 " ++ display (target p104 128 [.i (100), .i (330), .i (-10), .i (0)]))
#eval IO.println ("@p104.2 " ++ display (target p104 128 [.i (100), .i (330), .i (0), .i (10)]))
#eval IO.println ("@p104.3 " ++ display (target p104 128 [.i (100), .i (330), .i (0), .i (-10)]))
#eval IO.println ("@p104.4 " ++ display (target p104 128 [.i (100), .i (330), .i (10), .i (10)]))
#eval IO.println ("@p104.5 " ++ display (target p104 128 [.i (100), .i (330), .i (-10), .i (-10)]))
#eval IO.println ("@p104.6 " ++ display (target p104 128 [.i (100), .i (330), .i (10), .i (330)]))
#eval IO.println ("@p104.7 " ++ display (target p104 128 [.i (100), .i (330), .i (10), .i (340)]))

#eval IO.println ("@p105.0 " ++ display (target p105 128 [.i (25)]))
#eval IO.println ("@p105.1 " ++ display (target p105 128 [.i (37)]))
#eval IO.println ("@p105.2 " ++ display (target p105 128 [.i (1)]))
#eval IO.println ("@p105.3 " ++ display (target p105 128 [.i (4)]))
#eval IO.println ("@p105.4 " ++ display (target p105 128 [.i (0)]))
#eval IO.println ("@p105.5 " ++ display (target p105 128 [.f (Float.ofBits 4605380978949069210)]))

#eval IO.println ("@p108.0 " ++ display (target p108 128 [.i (-121)]))
#eval IO.println ("@p108.1 " ++ display (target p108 128 [.i (0)]))
#eval IO.println ("@p108.2 " ++ display (target p108 128 [.i (10)]))
#eval IO.println ("@p108.3 " ++ display (target p108 128 [.i (11)]))
#eval IO.println ("@p108.4 " ++ display (target p108 128 [.i (101)]))
#eval IO.println ("@p108.5 " ++ display (target p108 128 [.i (120)]))

#eval IO.println ("@p109.0 " ++ display (target p109 128 [.i (0), .i (20)]))

#eval IO.println ("@p111.0 " ++ display (target p111 128 [.i (0), .i (1), .i (0)]))
#eval IO.println ("@p111.1 " ++ display (target p111 128 [.i (0), .i (1), .i (1)]))
#eval IO.println ("@p111.2 " ++ display (target p111 128 [.i (1), .i (0), .i (0)]))
#eval IO.println ("@p111.3 " ++ display (target p111 128 [.i (1), .i (0), .i (1)]))
#eval IO.println ("@p111.4 " ++ display (target p111 128 [.i (2), .i (1), .i (0)]))
#eval IO.println ("@p111.5 " ++ display (target p111 128 [.i (0), .i (-1), .i (0)]))
#eval IO.println ("@p111.6 " ++ display (target p111 128 [.i (0), .i (1), .f (Float.ofBits 4607632778762754458)]))

#eval IO.println ("@p112.0 " ++ display (target p112 128 [.i (200000000), .i (200000000)]))
#eval IO.println ("@p112.1 " ++ display (target p112 128 [.i (299792458), .i (100000000)]))
#eval IO.println ("@p112.2 " ++ display (target p112 128 [.i (100000000), .i (299792458)]))

#eval IO.println ("@p119.0 " ++ display (target p119 128 [.i (0), .i (2), .vec [4, 5, 6, 7], .i (4)]))
#eval IO.println ("@p119.1 " ++ display (target p119 128 [.i (0), .i (3), .vec [4, 5, 6, 7], .i (-10)]))
#eval IO.println ("@p119.2 " ++ display (target p119 128 [.i (0), .i (1), .vec [-18, 2], .i (-18)]))
#eval IO.println ("@p119.3 " ++ display (target p119 128 [.i (0), .i (1), .vec [5], .i (5)]))
#eval IO.println ("@p119.4 " ++ display (target p119 128 [.i (0), .i (0), .vec [], .i (1)]))
