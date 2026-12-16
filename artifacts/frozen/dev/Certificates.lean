import PyLean.Runtime
open PyLean.Machine PyLean.Py
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
-- maths/numerical_analysis/nth_root.py :: nth_root
def p001 : Fn := routine ["radicand", "index", "tolerance"] (fun _ =>
  (seq [(seq []), (branch (call "not" [(call "isinstance" [(varE "radicand"),(lit (.str "int,float"))])]) (seq [(fail "TypeError")]) (seq [])), (branch (call "not" [(call "isinstance" [(varE "index"),(lit (.str "int"))])]) (seq [(fail "TypeError")]) (seq [])), (branch (op "LtE" (varE "index") (lit (.i (0)))) (seq [(fail "ValueError")]) (seq [])), (branch (call "not" [(call "isinstance" [(varE "tolerance"),(lit (.str "int,float"))])]) (seq [(fail "TypeError")]) (seq [])), (branch (op "LtE" (varE "tolerance") (lit (.i (0)))) (seq [(fail "ValueError")]) (seq [])), (branch (cond (op "Lt" (varE "radicand") (lit (.i (0)))) (op "Eq" (op "Mod" (varE "index") (lit (.i (2)))) (lit (.i (0)))) (op "Lt" (varE "radicand") (lit (.i (0))))) (seq [(assign ["error_message"] [(lit (.str "math domain error, radicand must be nonnegative for even index"))]), (fail "ValueError")]) (seq [])), (branch (op "Eq" (varE "radicand") (lit (.f (Float.ofBits 0)))) (seq [(ret (lit (.f (Float.ofBits 0))))]) (seq [])), (assign ["new_approximation"] [(varE "radicand")]), (assign ["old_approximation"] [(op "Add" (op "Add" (varE "new_approximation") (varE "tolerance")) (lit (.f (Float.ofBits 4591870180066957722))))]), (loop 1024 "$142.4" (op "LtE" (varE "tolerance") (call "abs" [(op "Sub" (varE "old_approximation") (varE "new_approximation"))])) (seq [(assign ["old_approximation"] [(varE "new_approximation")]), (assign ["first_summand"] [(op "Mult" (op "Div" (op "Sub" (varE "index") (lit (.i (1)))) (varE "index")) (varE "old_approximation"))]), (assign ["second_summand"] [(op "Div" (varE "radicand") (op "Mult" (varE "index") (call "math.pow" [(varE "old_approximation"), (op "Sub" (varE "index") (lit (.i (1))))])))]), (assign ["new_approximation"] [(op "Add" (varE "first_summand") (varE "second_summand"))])])), (ret (varE "new_approximation"))]))
theorem p001_preserves (depth : Nat) : source p001 depth = target p001 depth :=
  link p001 depth
#print axioms p001_preserves

-- maths/modular_division.py :: greatest_common_divisor
def p002 : Fn := routine ["a", "b"] (fun _ =>
  (seq [(seq []), (branch (op "Lt" (varE "a") (varE "b")) (seq [(assign ["a", "b"] [(varE "b"), (varE "a")])]) (seq [])), (loop 1024 "$148.4" (op "NotEq" (op "Mod" (varE "a") (varE "b")) (lit (.i (0)))) (seq [(assign ["a", "b"] [(varE "b"), (op "Mod" (varE "a") (varE "b"))])])), (ret (varE "b"))]))
theorem p002_preserves (depth : Nat) : source p002 depth = target p002 depth :=
  link p002 depth
#print axioms p002_preserves

-- bit_manipulation/power_of_4.py :: power_of_4
def p003 : Fn := routine ["number"] (fun _ =>
  (seq [(seq []), (branch (call "not" [(call "isinstance" [(varE "number"),(lit (.str "int"))])]) (seq [(fail "TypeError")]) (seq [])), (branch (op "LtE" (varE "number") (lit (.i (0)))) (seq [(fail "ValueError")]) (seq [])), (branch (op "Eq" (op "BitAnd" (varE "number") (op "Sub" (varE "number") (lit (.i (1))))) (lit (.i (0)))) (seq [(assign ["c"] [(lit (.i (0)))]), (loop 1024 "$56.8" (varE "number") (seq [(assign ["c"] [(op "Add" (varE "c") (lit (.i (1))))]), (assign ["number"] [(op "RShift" (varE "number") (lit (.i (1))))])])), (ret (op "Eq" (op "Mod" (varE "c") (lit (.i (2)))) (lit (.i (1)))))]) (seq [(ret (lit (.b false)))]))]))
theorem p003_preserves (depth : Nat) : source p003 depth = target p003 depth :=
  link p003 depth
#print axioms p003_preserves

-- maths/arc_length.py :: arc_length
def p004 : Fn := routine ["angle", "radius"] (fun _ =>
  (seq [(seq []), (ret (op "Mult" (op "Mult" (op "Mult" (lit (.i (2))) (lit (.f (Float.ofBits 4614256656552045848)))) (varE "radius")) (op "Div" (varE "angle") (lit (.i (360))))))]))
theorem p004_preserves (depth : Nat) : source p004 depth = target p004 depth :=
  link p004 depth
#print axioms p004_preserves

-- maths/binomial_coefficient.py :: binomial_coefficient
def p005 : Fn := routine ["n", "r"] (fun _ =>
  (seq [(seq []), (branch (cond (op "Lt" (varE "n") (lit (.i (0)))) (op "Lt" (varE "n") (lit (.i (0)))) (op "Lt" (varE "r") (lit (.i (0))))) (seq [(fail "ValueError")]) (seq [])), (branch (op "In" (lit (.i (0))) (call "vec" [(varE "n"), (varE "r")])) (seq [(ret (lit (.i (1))))]) (seq [])), (assign ["c"] [(comprehension "list" "i" (call "range" [(op "Add" (varE "r") (lit (.i (1))))]) (lit (.i (0))))]), (mutate (varE "c") (some (lit (.i (0)))) (lit (.i (1))) false), (each 1024 "$49.4" "i" (call "range" [(lit (.i (1))), (op "Add" (varE "n") (lit (.i (1))))]) (seq [(assign ["j"] [(call "min" [(varE "i"), (varE "r")])]), (loop 1024 "$52.8" (op "Gt" (varE "j") (lit (.i (0)))) (seq [(mutate (varE "c") (some (varE "j")) (op "Add" (call "item" [(varE "c"), (varE "j")]) (call "item" [(varE "c"), (op "Sub" (varE "j") (lit (.i (1))))])) false), (assign ["j"] [(op "Sub" (varE "j") (lit (.i (1))))])]))])), (ret (call "item" [(varE "c"), (varE "r")]))]))
theorem p005_preserves (depth : Nat) : source p005 depth = target p005 depth :=
  link p005 depth
#print axioms p005_preserves

-- maths/sum_of_geometric_progression.py :: sum_of_geometric_progression
def p006 : Fn := routine ["first_term", "common_ratio", "num_of_terms"] (fun _ =>
  (seq [(seq []), (branch (op "Eq" (varE "common_ratio") (lit (.i (1)))) (seq [(ret (op "Mult" (varE "num_of_terms") (varE "first_term")))]) (seq [])), (ret (op "Mult" (op "Div" (varE "first_term") (op "Sub" (lit (.i (1))) (varE "common_ratio"))) (op "Sub" (lit (.i (1))) (op "Pow" (varE "common_ratio") (varE "num_of_terms")))))]))
theorem p006_preserves (depth : Nat) : source p006 depth = target p006 depth :=
  link p006 depth
#print axioms p006_preserves

-- maths/line_intersection.py :: determinant
def p008 : Fn := routine ["m00", "m01", "m10", "m11"] (fun _ =>
  (seq [(seq []), (ret (op "Sub" (op "Mult" (varE "m00") (varE "m11")) (op "Mult" (varE "m10") (varE "m01"))))]))
theorem p008_preserves (depth : Nat) : source p008 depth = target p008 depth :=
  link p008 depth
#print axioms p008_preserves

-- bit_manipulation/missing_number.py :: find_missing_number
def p009 : Fn := routine ["nums"] (fun _ =>
  (seq [(seq []), (assign ["low"] [(call "min" [(varE "nums")])]), (assign ["high"] [(call "max" [(varE "nums")])]), (assign ["missing_number"] [(varE "high")]), (each 1024 "$31.4" "i" (call "range" [(varE "low"), (varE "high")]) (seq [(assign ["missing_number"] [(op "BitXor" (varE "missing_number") (op "BitXor" (varE "i") (call "item" [(varE "nums"), (op "Sub" (varE "i") (varE "low"))])))])])), (ret (varE "missing_number"))]))
theorem p009_preserves (depth : Nat) : source p009 depth = target p009 depth :=
  link p009 depth
#print axioms p009_preserves

-- searches/binary_search.py :: bisect_right
def p010 : Fn := routine ["sorted_collection", "item", "lo", "hi"] (fun _ =>
  (seq [(seq []), (branch (op "Lt" (varE "hi") (lit (.i (0)))) (seq [(assign ["hi"] [(call "len" [(varE "sorted_collection")])])]) (seq [])), (loop 1024 "$102.4" (op "Lt" (varE "lo") (varE "hi")) (seq [(assign ["mid"] [(op "Add" (varE "lo") (op "FloorDiv" (op "Sub" (varE "hi") (varE "lo")) (lit (.i (2)))))]), (branch (op "LtE" (call "item" [(varE "sorted_collection"), (varE "mid")]) (varE "item")) (seq [(assign ["lo"] [(op "Add" (varE "mid") (lit (.i (1))))])]) (seq [(assign ["hi"] [(varE "mid")])]))])), (ret (varE "lo"))]))
theorem p010_preserves (depth : Nat) : source p010 depth = target p010 depth :=
  link p010 depth
#print axioms p010_preserves

-- bit_manipulation/reverse_bits.py :: reverse_bit
def p013 : Fn := routine ["number"] (fun _ =>
  (seq [(seq []), (branch (call "not" [(call "isinstance" [(varE "number"),(lit (.str "int"))])]) (seq [(fail "TypeError")]) (seq [])), (branch (op "Lt" (varE "number") (lit (.i (0)))) (seq [(fail "ValueError")]) (seq [])), (assign ["result"] [(lit (.i (0)))]), (each 1024 "$71.4" "_" (call "range" [(lit (.i (32)))]) (seq [(assign ["result"] [(op "LShift" (varE "result") (lit (.i (1))))]), (assign ["end_bit"] [(op "BitAnd" (varE "number") (lit (.i (1))))]), (assign ["number"] [(op "RShift" (varE "number") (lit (.i (1))))]), (assign ["result"] [(op "BitOr" (varE "result") (varE "end_bit"))])])), (ret (varE "result"))]))
theorem p013_preserves (depth : Nat) : source p013 depth = target p013 depth :=
  link p013 depth
#print axioms p013_preserves

-- maths/derangement.py :: derangement
def p014 : Fn := routine ["objects"] (fun _ =>
  (seq [(seq []), (branch (op "Lt" (varE "objects") (lit (.i (0)))) (seq [(fail "ValueError")]) (seq [])), (branch (op "In" (varE "objects") (call "vec" [(lit (.i (0))), (lit (.i (1)))])) (seq [(ret (lit (.i (0))))]) (seq [])), (assign ["derange_1"] [(lit (.i (1)))]), (assign ["derange_2"] [(lit (.i (0)))]), (assign ["answer"] [(lit (.i (1)))]), (each 1024 "$37.4" "i" (call "range" [(lit (.i (3))), (op "Add" (varE "objects") (lit (.i (1))))]) (seq [(assign ["answer"] [(op "Mult" (op "Sub" (varE "i") (lit (.i (1)))) (op "Add" (varE "derange_1") (varE "derange_2")))]), (assign ["derange_2"] [(varE "derange_1")]), (assign ["derange_1"] [(varE "answer")])])), (ret (varE "answer"))]))
theorem p014_preserves (depth : Nat) : source p014 depth = target p014 depth :=
  link p014 depth
#print axioms p014_preserves

-- divide_and_conquer/power.py :: actual_power
def p015 : Fn := routine ["a", "b"] (fun recur =>
  (seq [(seq []), (branch (op "Eq" (varE "b") (lit (.i (0)))) (seq [(ret (lit (.i (1))))]) (seq [])), (assign ["half"] [(invoke recur [(varE "a"), (op "FloorDiv" (varE "b") (lit (.i (2))))])]), (branch (op "Eq" (op "Mod" (varE "b") (lit (.i (2)))) (lit (.i (0)))) (seq [(ret (op "Mult" (varE "half") (varE "half")))]) (seq [(ret (op "Mult" (op "Mult" (varE "a") (varE "half")) (varE "half")))]))]))
theorem p015_preserves (depth : Nat) : source p015 depth = target p015 depth :=
  link p015 depth
#print axioms p015_preserves

-- maths/combinations.py :: combinations
def p016 : Fn := routine ["n", "k"] (fun _ =>
  (seq [(seq []), (branch (cond (op "Lt" (varE "n") (varE "k")) (op "Lt" (varE "n") (varE "k")) (op "Lt" (varE "k") (lit (.i (0))))) (seq [(fail "ValueError")]) (seq [])), (assign ["res"] [(lit (.i (1)))]), (each 1024 "$38.4" "i" (call "range" [(varE "k")]) (seq [(assign ["res"] [(op "Mult" (varE "res") (op "Sub" (varE "n") (varE "i")))]), (assign ["res"] [(op "FloorDiv" (varE "res") (op "Add" (varE "i") (lit (.i (1)))))])])), (ret (varE "res"))]))
theorem p016_preserves (depth : Nat) : source p016 depth = target p016 depth :=
  link p016 depth
#print axioms p016_preserves

-- searches/double_linear_search.py :: double_linear_search
def p017 : Fn := routine ["array", "search_item"] (fun _ =>
  (seq [(seq []), (assign ["start_ind", "end_ind"] [(lit (.i (0))), (op "Sub" (call "len" [(varE "array")]) (lit (.i (1))))]), (loop 1024 "$24.4" (op "LtE" (varE "start_ind") (varE "end_ind")) (seq [(branch (op "Eq" (call "item" [(varE "array"), (varE "start_ind")]) (varE "search_item")) (seq [(ret (varE "start_ind"))]) (seq [(branch (op "Eq" (call "item" [(varE "array"), (varE "end_ind")]) (varE "search_item")) (seq [(ret (varE "end_ind"))]) (seq [(assign ["start_ind"] [(op "Add" (varE "start_ind") (lit (.i (1))))]), (assign ["end_ind"] [(op "Sub" (varE "end_ind") (lit (.i (1))))])]))]))])), (ret (call "neg" [(lit (.i (1)))]))]))
theorem p017_preserves (depth : Nat) : source p017 depth = target p017 depth :=
  link p017 depth
#print axioms p017_preserves

-- physics/maxwells_equations.py :: gauss_law_magnetic
def p018 : Fn := routine ["surface_area"] (fun _ =>
  (seq [(seq []), (branch (op "Lt" (varE "surface_area") (lit (.i (0)))) (seq [(fail "ValueError")]) (seq [])), (assign ["magnetic_flux"] [(lit (.f (Float.ofBits 0)))]), (assign ["tolerance"] [(lit (.f (Float.ofBits 4457293557087583675)))]), (ret (op "LtE" (call "abs" [(varE "magnetic_flux")]) (varE "tolerance")))]))
theorem p018_preserves (depth : Nat) : source p018 depth = target p018 depth :=
  link p018 depth
#print axioms p018_preserves

-- maths/special_numbers/deficient_numbers.py :: is_deficient_number
def p019 : Fn := routine ["number"] (fun _ =>
  (seq [(seq []), (branch (call "not" [(call "isinstance" [(varE "number"),(lit (.str "int"))])]) (seq [(fail "TypeError")]) (seq [])), (branch (op "Lt" (varE "number") (lit (.i (1)))) (seq [(ret (lit (.b false)))]) (seq [])), (branch (op "Eq" (varE "number") (lit (.i (1)))) (seq [(ret (lit (.b true)))]) (seq [])), (assign ["divisor_sum"] [(lit (.i (1)))]), (each 1024 "$49.4" "i" (call "range" [(lit (.i (2))), (op "Add" (call "int" [(op "Pow" (varE "number") (lit (.f (Float.ofBits 4602678819172646912))))]) (lit (.i (1))))]) (seq [(branch (op "Eq" (op "Mod" (varE "number") (varE "i")) (lit (.i (0)))) (seq [(assign ["divisor_sum"] [(op "Add" (varE "divisor_sum") (varE "i"))]), (branch (op "NotEq" (varE "i") (op "FloorDiv" (varE "number") (varE "i"))) (seq [(assign ["divisor_sum"] [(op "Add" (varE "divisor_sum") (op "FloorDiv" (varE "number") (varE "i")))])]) (seq []))]) (seq []))])), (ret (op "Lt" (varE "divisor_sum") (varE "number")))]))
theorem p019_preserves (depth : Nat) : source p019 depth = target p019 depth :=
  link p019 depth
#print axioms p019_preserves

-- maths/volume.py :: vol_sphere
def p020 : Fn := routine ["radius"] (fun _ =>
  (seq [(seq []), (branch (op "Lt" (varE "radius") (lit (.i (0)))) (seq [(fail "ValueError")]) (seq [])), (ret (op "Mult" (op "Mult" (op "Div" (lit (.i (4))) (lit (.i (3)))) (lit (.f (Float.ofBits 4614256656552045848)))) (call "math.pow" [(varE "radius"), (lit (.i (3)))])))]))
theorem p020_preserves (depth : Nat) : source p020 depth = target p020 depth :=
  link p020 depth
#print axioms p020_preserves

-- maths/special_numbers/carmichael_number.py :: power
def p024 : Fn := routine ["x", "y", "mod"] (fun recur =>
  (seq [(seq []), (branch (op "Eq" (varE "y") (lit (.i (0)))) (seq [(ret (lit (.i (1))))]) (seq [])), (assign ["temp"] [(op "Mod" (invoke recur [(varE "x"), (op "FloorDiv" (varE "y") (lit (.i (2)))), (varE "mod")]) (varE "mod"))]), (assign ["temp"] [(op "Mod" (op "Mult" (varE "temp") (varE "temp")) (varE "mod"))]), (branch (op "Eq" (op "Mod" (varE "y") (lit (.i (2)))) (lit (.i (1)))) (seq [(assign ["temp"] [(op "Mod" (op "Mult" (varE "temp") (varE "x")) (varE "mod"))])]) (seq [])), (ret (varE "temp"))]))
theorem p024_preserves (depth : Nat) : source p024 depth = target p024 depth :=
  link p024 depth
#print axioms p024_preserves

-- physics/mirror_formulae.py :: focal_length
def p025 : Fn := routine ["distance_of_object", "distance_of_image"] (fun _ =>
  (seq [(seq []), (branch (cond (op "Eq" (varE "distance_of_object") (lit (.i (0)))) (op "Eq" (varE "distance_of_object") (lit (.i (0)))) (op "Eq" (varE "distance_of_image") (lit (.i (0))))) (seq [(fail "ValueError")]) (seq [])), (assign ["focal_length"] [(op "Div" (lit (.i (1))) (op "Add" (op "Div" (lit (.i (1))) (varE "distance_of_object")) (op "Div" (lit (.i (1))) (varE "distance_of_image"))))]), (ret (varE "focal_length"))]))
theorem p025_preserves (depth : Nat) : source p025 depth = target p025 depth :=
  link p025 depth
#print axioms p025_preserves

-- sorts/pigeon_sort.py :: pigeon_sort
def p027 : Fn := routine ["array"] (fun _ =>
  (seq [(seq []), (branch (op "Eq" (call "len" [(varE "array")]) (lit (.i (0)))) (seq [(ret (varE "array"))]) (seq [])), (assign ["_min", "_max"] [(call "min" [(varE "array")]), (call "max" [(varE "array")])]), (assign ["holes_range"] [(op "Add" (op "Sub" (varE "_max") (varE "_min")) (lit (.i (1))))]), (assign ["holes", "holes_repeat"] [(op "Mult" (call "vec" [(lit (.i (0)))]) (varE "holes_range")), (op "Mult" (call "vec" [(lit (.i (0)))]) (varE "holes_range"))]), (each 1024 "$38.4" "i" (varE "array") (seq [(assign ["index"] [(op "Sub" (varE "i") (varE "_min"))]), (mutate (varE "holes") (some (varE "index")) (varE "i") false), (mutate (varE "holes_repeat") (some (varE "index")) (op "Add" (call "item" [(varE "holes_repeat"), (varE "index")]) (lit (.i (1)))) false)])), (assign ["index"] [(lit (.i (0)))]), (each 1024 "$45.4" "i" (call "range" [(varE "holes_range")]) (seq [(loop 1024 "$46.8" (op "Gt" (call "item" [(varE "holes_repeat"), (varE "i")]) (lit (.i (0)))) (seq [(mutate (varE "array") (some (varE "index")) (call "item" [(varE "holes"), (varE "i")]) false), (assign ["index"] [(op "Add" (varE "index") (lit (.i (1))))]), (mutate (varE "holes_repeat") (some (varE "i")) (op "Sub" (call "item" [(varE "holes_repeat"), (varE "i")]) (lit (.i (1)))) false)]))])), (ret (varE "array"))]))
theorem p027_preserves (depth : Nat) : source p027 depth = target p027 depth :=
  link p027 depth
#print axioms p027_preserves

-- maths/josephus_problem.py :: josephus_iterative
def p028 : Fn := routine ["num_people", "step_size"] (fun _ =>
  (seq [(seq []), (assign ["circle"] [(call "list" [(call "range" [(lit (.i (1))), (op "Add" (varE "num_people") (lit (.i (1))))])])]), (assign ["current"] [(lit (.i (0)))]), (loop 1024 "$120.4" (op "Gt" (call "len" [(varE "circle")]) (lit (.i (1)))) (seq [(assign ["current"] [(op "Mod" (op "Sub" (op "Add" (varE "current") (varE "step_size")) (lit (.i (1)))) (call "len" [(varE "circle")]))]), (mutate (varE "circle") (some (varE "current")) (lit (.nil)) true)])), (ret (call "item" [(varE "circle"), (lit (.i (0)))]))]))
theorem p028_preserves (depth : Nat) : source p028 depth = target p028 depth :=
  link p028 depth
#print axioms p028_preserves

-- dynamic_programming/minimum_size_subarray_sum.py :: minimum_subarray_sum
def p029 : Fn := routine ["target", "numbers"] (fun _ =>
  (seq [(seq []), (branch (call "not" [(varE "numbers")]) (seq [(ret (lit (.i (0))))]) (seq [])), (branch (cond (op "Eq" (varE "target") (lit (.i (0)))) (op "In" (varE "target") (varE "numbers")) (op "Eq" (varE "target") (lit (.i (0))))) (seq [(ret (lit (.i (0))))]) (seq [])), (branch (cond (call "not" [(call "isinstance" [(varE "numbers"),(lit (.str "list,tuple"))])]) (call "not" [(call "isinstance" [(varE "numbers"),(lit (.str "list,tuple"))])]) (call "not" [(comprehension "all" "number" (varE "numbers") (call "isinstance" [(varE "number"),(lit (.str "int"))]))])) (seq [(fail "ValueError")]) (seq [])), (seq [(assign ["left"] [(lit (.i (0)))]), (assign ["right"] [(lit (.i (0)))]), (assign ["curr_sum"] [(lit (.i (0)))])]), (assign ["min_len"] [(lit (.i (9223372036854775807)))]), (loop 1024 "$54.4" (op "Lt" (varE "right") (call "len" [(varE "numbers")])) (seq [(assign ["curr_sum"] [(op "Add" (varE "curr_sum") (call "item" [(varE "numbers"), (varE "right")]))]), (loop 1024 "$56.8" (cond (op "GtE" (varE "curr_sum") (varE "target")) (op "LtE" (varE "left") (varE "right")) (op "GtE" (varE "curr_sum") (varE "target"))) (seq [(assign ["min_len"] [(call "min" [(varE "min_len"), (op "Add" (op "Sub" (varE "right") (varE "left")) (lit (.i (1))))])]), (assign ["curr_sum"] [(op "Sub" (varE "curr_sum") (call "item" [(varE "numbers"), (varE "left")]))]), (assign ["left"] [(op "Add" (varE "left") (lit (.i (1))))])])), (assign ["right"] [(op "Add" (varE "right") (lit (.i (1))))])])), (ret (cond (op "Eq" (varE "min_len") (lit (.i (9223372036854775807)))) (lit (.i (0))) (varE "min_len")))]))
theorem p029_preserves (depth : Nat) : source p029 depth = target p029 depth :=
  link p029 depth
#print axioms p029_preserves

-- maths/perfect_cube.py :: perfect_cube
def p030 : Fn := routine ["n"] (fun _ =>
  (seq [(seq []), (assign ["val"] [(op "Pow" (varE "n") (op "Div" (lit (.i (1))) (lit (.i (3)))))]), (ret (op "Eq" (op "Mult" (op "Mult" (varE "val") (varE "val")) (varE "val")) (varE "n")))]))
theorem p030_preserves (depth : Nat) : source p030 depth = target p030 depth :=
  link p030 depth
#print axioms p030_preserves

-- physics/ideal_gas_law.py :: volume_of_gas_system
def p031 : Fn := routine ["moles", "kelvin", "pressure"] (fun _ =>
  (seq [(seq []), (branch (cond (op "Lt" (varE "moles") (lit (.i (0)))) (op "Lt" (varE "moles") (lit (.i (0)))) (cond (op "Lt" (varE "kelvin") (lit (.i (0)))) (op "Lt" (varE "kelvin") (lit (.i (0)))) (op "Lt" (varE "pressure") (lit (.i (0)))))) (seq [(fail "ValueError")]) (seq [])), (ret (op "Div" (op "Mult" (op "Mult" (varE "moles") (varE "kelvin")) (lit (.f (Float.ofBits 4620870244050381669)))) (varE "pressure")))]))
theorem p031_preserves (depth : Nat) : source p031 depth = target p031 depth :=
  link p031 depth
#print axioms p031_preserves

-- boolean_algebra/nimply_gate.py :: nimply_gate
def p032 : Fn := routine ["input_1", "input_2"] (fun _ =>
  (seq [(seq []), (ret (call "int" [(cond (op "Eq" (varE "input_1") (lit (.i (1)))) (op "Eq" (varE "input_2") (lit (.i (0)))) (op "Eq" (varE "input_1") (lit (.i (1)))))]))]))
theorem p032_preserves (depth : Nat) : source p032 depth = target p032 depth :=
  link p032 depth
#print axioms p032_preserves

-- maths/special_numbers/triangular_numbers.py :: triangular_number
def p036 : Fn := routine ["position"] (fun _ =>
  (seq [(seq []), (branch (op "Lt" (varE "position") (lit (.i (0)))) (seq [(fail "ValueError")]) (seq [])), (ret (op "FloorDiv" (op "Mult" (varE "position") (op "Add" (varE "position") (lit (.i (1))))) (lit (.i (2)))))]))
theorem p036_preserves (depth : Nat) : source p036 depth = target p036 depth :=
  link p036 depth
#print axioms p036_preserves

-- bit_manipulation/numbers_different_signs.py :: different_signs
def p037 : Fn := routine ["num1", "num2"] (fun _ =>
  (seq [(seq []), (ret (op "Lt" (op "BitXor" (varE "num1") (varE "num2")) (lit (.i (0)))))]))
theorem p037_preserves (depth : Nat) : source p037 depth = target p037 depth :=
  link p037 depth
#print axioms p037_preserves

-- maths/double_factorial.py :: double_factorial_iterative
def p038 : Fn := routine ["num"] (fun _ =>
  (seq [(seq []), (branch (call "not" [(call "isinstance" [(varE "num"),(lit (.str "int"))])]) (seq [(fail "ValueError")]) (seq [])), (branch (op "Lt" (varE "num") (lit (.i (0)))) (seq [(fail "ValueError")]) (seq [])), (assign ["value"] [(lit (.i (1)))]), (each 1024 "$52.4" "i" (call "range" [(varE "num"), (lit (.i (0))), (call "neg" [(lit (.i (2)))])]) (seq [(assign ["value"] [(op "Mult" (varE "value") (varE "i"))])])), (ret (varE "value"))]))
theorem p038_preserves (depth : Nat) : source p038 depth = target p038 depth :=
  link p038 depth
#print axioms p038_preserves

-- maths/two_sum.py :: two_sum
def p040 : Fn := routine ["nums", "target"] (fun _ =>
  (seq [(seq []), (assign ["chk_map"] [(lit (.fields false []))]), (each 1024 "$36.4" "val" (varE "nums") (seq [(assign ["index"] [varE "$36.4index"]), (seq [(assign ["compl"] [(op "Sub" (varE "target") (varE "val"))]), (branch (op "In" (varE "compl") (varE "chk_map")) (seq [(ret (call "vec" [(call "item" [(varE "chk_map"), (varE "compl")]), (varE "index")]))]) (seq [])), (mutate (varE "chk_map") (some (varE "val")) (varE "index") false)])])), (ret (call "vec" []))]))
theorem p040_preserves (depth : Nat) : source p040 depth = target p040 depth :=
  link p040 depth
#print axioms p040_preserves

-- physics/reynolds_number.py :: reynolds_number
def p042 : Fn := routine ["density", "velocity", "diameter", "viscosity"] (fun _ =>
  (seq [(seq []), (branch (cond (op "LtE" (varE "density") (lit (.i (0)))) (op "LtE" (varE "density") (lit (.i (0)))) (cond (op "LtE" (varE "diameter") (lit (.i (0)))) (op "LtE" (varE "diameter") (lit (.i (0)))) (op "LtE" (varE "viscosity") (lit (.i (0)))))) (seq [(fail "ValueError")]) (seq [])), (ret (op "Div" (op "Mult" (op "Mult" (varE "density") (call "abs" [(varE "velocity")])) (varE "diameter")) (varE "viscosity")))]))
theorem p042_preserves (depth : Nat) : source p042 depth = target p042 depth :=
  link p042 depth
#print axioms p042_preserves

-- maths/average_absolute_deviation.py :: average_absolute_deviation
def p044 : Fn := routine ["nums"] (fun _ =>
  (seq [(seq []), (branch (call "not" [(varE "nums")]) (seq [(fail "ValueError")]) (seq [])), (assign ["average"] [(op "Div" (call "sum" [(varE "nums")]) (call "len" [(varE "nums")]))]), (ret (op "Div" (comprehension "sum" "x" (varE "nums") (call "abs" [(op "Sub" (varE "x") (varE "average"))])) (call "len" [(varE "nums")])))]))
theorem p044_preserves (depth : Nat) : source p044 depth = target p044 depth :=
  link p044 depth
#print axioms p044_preserves

-- maths/abs.py :: abs_min
def p045Dep : Fn := routine ["num"] (fun _ =>
  (seq [(seq []), (ret (cond (op "Lt" (varE "num") (lit (.i (0)))) (call "neg" [(varE "num")]) (varE "num")))]))
theorem p045Dep_preserves (depth : Nat) : source p045Dep depth = target p045Dep depth :=
  link p045Dep depth
#print axioms p045Dep_preserves
def p045With (dependency : List V → S) : Fn :=
  routine ["x"] (fun _ => (seq [(seq []), (branch (op "Eq" (call "len" [(varE "x")]) (lit (.i (0)))) (seq [(fail "ValueError")]) (seq [])), (assign ["j"] [(call "item" [(varE "x"), (lit (.i (0)))])]), (each 1024 "$32.4" "i" (varE "x") (seq [(branch (op "Lt" (readOnly dependency [(varE "i")]) (readOnly dependency [(varE "j")])) (seq [(assign ["j"] [(varE "i")])]) (seq []))])), (ret (varE "j"))]))
def p045 := p045With (target p045Dep 128)
theorem p045_preserves (depth : Nat) :
    source (p045With (source p045Dep 128)) depth = target p045 depth :=
  linked p045Dep p045With 128 depth
#print axioms p045_preserves

-- boolean_algebra/xor_gate.py :: xor_gate
def p046 : Fn := routine ["input_1", "input_2"] (fun _ =>
  (seq [(seq []), (ret (op "Mod" (call "count" [(call "vec" [(varE "input_1"), (varE "input_2")]), (lit (.i (0)))]) (lit (.i (2)))))]))
theorem p046_preserves (depth : Nat) : source p046 depth = target p046 depth :=
  link p046 depth
#print axioms p046_preserves

-- bit_manipulation/parity.py :: parity
def p047 : Fn := routine ["number"] (fun _ =>
  (seq [(seq []), (branch (op "Lt" (varE "number") (lit (.i (0)))) (seq [(fail "ValueError")]) (seq [])), (assign ["p"] [(lit (.i (0)))]), (loop 1024 "$34.4" (varE "number") (seq [(assign ["p"] [(op "BitXor" (varE "p") (lit (.i (1))))]), (assign ["number"] [(op "BitAnd" (varE "number") (op "Sub" (varE "number") (lit (.i (1)))))])])), (ret (varE "p"))]))
theorem p047_preserves (depth : Nat) : source p047 depth = target p047 depth :=
  link p047 depth
#print axioms p047_preserves

-- maths/sylvester_sequence.py :: sylvester
def p048 : Fn := routine ["number"] (fun recur =>
  (seq [(seq []), (branch (call "isinstance" [(varE "number"),(lit (.str "int"))]) (seq []) (fail "AssertionError")), (branch (op "Eq" (varE "number") (lit (.i (1)))) (seq [(ret (lit (.i (2))))]) (seq [(branch (op "Lt" (varE "number") (lit (.i (1)))) (seq [(fail "ValueError")]) (seq [(assign ["num"] [(invoke recur [(op "Sub" (varE "number") (lit (.i (1))))])]), (assign ["lower"] [(op "Sub" (varE "num") (lit (.i (1))))]), (assign ["upper"] [(varE "num")]), (ret (op "Add" (op "Mult" (varE "lower") (varE "upper")) (lit (.i (1)))))]))]))]))
theorem p048_preserves (depth : Nat) : source p048 depth = target p048 depth :=
  link p048 depth
#print axioms p048_preserves

-- boolean_algebra/nor_gate.py :: nor_gate
def p049 : Fn := routine ["input_1", "input_2"] (fun _ =>
  (seq [(seq []), (ret (call "int" [(cond (op "Eq" (varE "input_1") (varE "input_2")) (op "Eq" (varE "input_2") (lit (.i (0)))) (lit (.b false)))]))]))
theorem p049_preserves (depth : Nat) : source p049 depth = target p049 depth :=
  link p049 depth
#print axioms p049_preserves

-- bit_manipulation/is_even.py :: is_even
def p052 : Fn := routine ["number"] (fun _ =>
  (seq [(seq []), (branch (cond (call "not" [(call "isinstance" [(varE "number"),(lit (.str "int"))])]) (call "not" [(call "isinstance" [(varE "number"),(lit (.str "int"))])]) (call "isinstance" [(varE "number"),(lit (.str "bool"))])) (seq [(fail "TypeError")]) (seq [])), (ret (op "Eq" (op "BitAnd" (varE "number") (lit (.i (1)))) (lit (.i (0)))))]))
theorem p052_preserves (depth : Nat) : source p052 depth = target p052 depth :=
  link p052 depth
#print axioms p052_preserves

-- maths/power_using_recursion.py :: power
def p053 : Fn := routine ["base", "exponent"] (fun recur =>
  (seq [(seq []), (ret (cond (varE "exponent") (op "Mult" (varE "base") (invoke recur [(varE "base"), (op "Sub" (varE "exponent") (lit (.i (1))))])) (lit (.i (1)))))]))
theorem p053_preserves (depth : Nat) : source p053 depth = target p053 depth :=
  link p053 depth
#print axioms p053_preserves

-- physics/rms_speed_of_molecule.py :: rms_speed_of_molecule
def p054 : Fn := routine ["temperature", "molar_mass"] (fun _ =>
  (seq [(seq []), (branch (op "Lt" (varE "temperature") (lit (.i (0)))) (seq [(fail "Exception")]) (seq [])), (branch (op "LtE" (varE "molar_mass") (lit (.i (0)))) (seq [(fail "Exception")]) (seq [])), (ret (op "Pow" (op "Div" (op "Mult" (op "Mult" (lit (.i (3))) (lit (.f (Float.ofBits 4620870242811891771)))) (varE "temperature")) (varE "molar_mass")) (lit (.f (Float.ofBits 4602678819172646912)))))]))
theorem p054_preserves (depth : Nat) : source p054 depth = target p054 depth :=
  link p054 depth
#print axioms p054_preserves

-- maths/signum.py :: signum
def p056 : Fn := routine ["num"] (fun _ =>
  (seq [(seq []), (branch (op "Lt" (varE "num") (lit (.i (0)))) (seq [(ret (call "neg" [(lit (.i (1)))]))]) (seq [])), (ret (cond (varE "num") (lit (.i (1))) (lit (.i (0)))))]))
theorem p056_preserves (depth : Nat) : source p056 depth = target p056 depth :=
  link p056 depth
#print axioms p056_preserves

-- bit_manipulation/find_unique_number.py :: find_unique_number
def p057 : Fn := routine ["arr"] (fun _ =>
  (seq [(seq []), (branch (call "not" [(varE "arr")]) (seq [(fail "ValueError")]) (seq [])), (branch (call "not" [(comprehension "all" "x" (varE "arr") (call "isinstance" [(varE "x"),(lit (.str "int"))]))]) (seq [(fail "TypeError")]) (seq [])), (assign ["result"] [(lit (.i (0)))]), (each 1024 "$29.4" "num" (varE "arr") (seq [(assign ["result"] [(op "BitXor" (varE "result") (varE "num"))])])), (ret (varE "result"))]))
theorem p057_preserves (depth : Nat) : source p057 depth = target p057 depth :=
  link p057 depth
#print axioms p057_preserves

-- boolean_algebra/or_gate.py :: or_gate
def p058 : Fn := routine ["input_1", "input_2"] (fun _ =>
  (seq [(seq []), (ret (call "int" [(op "NotEq" (call "count" [(call "vec" [(varE "input_1"), (varE "input_2")]), (lit (.i (1)))]) (lit (.i (0))))]))]))
theorem p058_preserves (depth : Nat) : source p058 depth = target p058 depth :=
  link p058 depth
#print axioms p058_preserves

-- dynamic_programming/climbing_stairs.py :: climb_stairs
def p059 : Fn := routine ["number_of_steps"] (fun _ =>
  (seq [(seq []), (branch (cond (call "isinstance" [(varE "number_of_steps"),(lit (.str "int"))]) (op "Gt" (varE "number_of_steps") (lit (.i (0)))) (call "isinstance" [(varE "number_of_steps"),(lit (.str "int"))])) (seq []) (fail "AssertionError")), (branch (op "Eq" (varE "number_of_steps") (lit (.i (1)))) (seq [(ret (lit (.i (1))))]) (seq [])), (assign ["previous", "current"] [(lit (.i (1))), (lit (.i (1)))]), (each 1024 "$34.4" "_" (call "range" [(op "Sub" (varE "number_of_steps") (lit (.i (1))))]) (seq [(assign ["current", "previous"] [(op "Add" (varE "current") (varE "previous")), (varE "current")])])), (ret (varE "current"))]))
theorem p059_preserves (depth : Nat) : source p059 depth = target p059 depth :=
  link p059 depth
#print axioms p059_preserves

-- bit_manipulation/index_of_rightmost_set_bit.py :: get_index_of_rightmost_set_bit
def p061 : Fn := routine ["number"] (fun _ =>
  (seq [(seq []), (branch (cond (call "not" [(call "isinstance" [(varE "number"),(lit (.str "int"))])]) (call "not" [(call "isinstance" [(varE "number"),(lit (.str "int"))])]) (op "Lt" (varE "number") (lit (.i (0))))) (seq [(fail "ValueError")]) (seq [])), (assign ["intermediate"] [(op "BitAnd" (varE "number") (call "invert" [(op "Sub" (varE "number") (lit (.i (1))))]))]), (assign ["index"] [(lit (.i (0)))]), (loop 1024 "$37.4" (varE "intermediate") (seq [(assign ["intermediate"] [(op "RShift" (varE "intermediate") (lit (.i (1))))]), (assign ["index"] [(op "Add" (varE "index") (lit (.i (1))))])])), (ret (op "Sub" (varE "index") (lit (.i (1)))))]))
theorem p061_preserves (depth : Nat) : source p061 depth = target p061 depth :=
  link p061 depth
#print axioms p061_preserves

-- sorts/stalin_sort.py :: stalin_sort
def p063 : Fn := routine ["sequence"] (fun _ =>
  (seq [(seq []), (branch (call "not" [(varE "sequence")]) (seq [(ret (call "vec" []))]) (seq [])), (assign ["result"] [(call "vec" [(call "item" [(varE "sequence"), (lit (.i (0)))])])]), (each 1024 "$46.4" "element" (call "tail" [(varE "sequence"), (lit (.i (1)))]) (seq [(branch (op "GtE" (varE "element") (call "item" [(varE "result"), (call "neg" [(lit (.i (1)))])])) (seq [(mutate (varE "result") none (varE "element") false)]) (seq []))])), (ret (varE "result"))]))
theorem p063_preserves (depth : Nat) : source p063 depth = target p063 depth :=
  link p063 depth
#print axioms p063_preserves

-- maths/joint_probability_distribution.py :: standard_deviation
def p064 : Fn := routine ["variance"] (fun _ =>
  (seq [(seq []), (ret (op "Pow" (varE "variance") (lit (.f (Float.ofBits 4602678819172646912)))))]))
theorem p064_preserves (depth : Nat) : source p064 depth = target p064 depth :=
  link p064 depth
#print axioms p064_preserves

-- dynamic_programming/iterating_through_submasks.py :: list_of_submasks
def p066 : Fn := routine ["mask"] (fun _ =>
  (seq [(seq []), (branch (cond (call "isinstance" [(varE "mask"),(lit (.str "int"))]) (op "Gt" (varE "mask") (lit (.i (0)))) (call "isinstance" [(varE "mask"),(lit (.str "int"))])) (seq []) (fail "AssertionError")), (seq []), (assign ["all_submasks"] [(call "vec" [])]), (assign ["submask"] [(varE "mask")]), (loop 1024 "$52.4" (varE "submask") (seq [(mutate (varE "all_submasks") none (varE "submask") false), (assign ["submask"] [(op "BitAnd" (op "Sub" (varE "submask") (lit (.i (1)))) (varE "mask"))])])), (ret (varE "all_submasks"))]))
theorem p066_preserves (depth : Nat) : source p066 depth = target p066 depth :=
  link p066 depth
#print axioms p066_preserves

-- boolean_algebra/and_gate.py :: n_input_and_gate
def p067 : Fn := routine ["inputs"] (fun _ =>
  (seq [(seq []), (branch (call "not" [(call "isinstance" [(varE "inputs"),(lit (.str "list"))])]) (seq [(fail "TypeError")]) (seq [])), (branch (call "not" [(varE "inputs")]) (seq [(fail "ValueError")]) (seq [])), (each 1024 "$83.4" "item" (varE "inputs") (seq [(branch (call "not" [(call "isinstance" [(varE "item"),(lit (.str "int"))])]) (seq [(fail "TypeError")]) (seq [])), (branch (op "NotIn" (varE "item") (call "vec" [(lit (.i (0))), (lit (.i (1)))])) (seq [(fail "ValueError")]) (seq []))])), (ret (call "int" [(call "all" [(varE "inputs")])]))]))
theorem p067_preserves (depth : Nat) : source p067 depth = target p067 depth :=
  link p067 depth
#print axioms p067_preserves

-- boolean_algebra/nand_gate.py :: nand_gate
def p068 : Fn := routine ["input_1", "input_2"] (fun _ =>
  (seq [(seq []), (ret (call "int" [(call "not" [(cond (varE "input_1") (varE "input_2") (varE "input_1"))])]))]))
theorem p068_preserves (depth : Nat) : source p068 depth = target p068 depth :=
  link p068 depth
#print axioms p068_preserves

-- maths/special_numbers/ugly_numbers.py :: ugly_numbers
def p069 : Fn := routine ["n"] (fun _ =>
  (seq [(seq []), (assign ["ugly_nums"] [(call "vec" [(lit (.i (1)))])]), (assign ["i2", "i3", "i5"] [(lit (.i (0))), (lit (.i (0))), (lit (.i (0)))]), (assign ["next_2"] [(op "Mult" (call "item" [(varE "ugly_nums"), (varE "i2")]) (lit (.i (2))))]), (assign ["next_3"] [(op "Mult" (call "item" [(varE "ugly_nums"), (varE "i3")]) (lit (.i (3))))]), (assign ["next_5"] [(op "Mult" (call "item" [(varE "ugly_nums"), (varE "i5")]) (lit (.i (5))))]), (each 1024 "$35.4" "_" (call "range" [(lit (.i (1))), (varE "n")]) (seq [(assign ["next_num"] [(call "min" [(varE "next_2"), (varE "next_3"), (varE "next_5")])]), (mutate (varE "ugly_nums") none (varE "next_num") false), (branch (op "Eq" (varE "next_num") (varE "next_2")) (seq [(assign ["i2"] [(op "Add" (varE "i2") (lit (.i (1))))]), (assign ["next_2"] [(op "Mult" (call "item" [(varE "ugly_nums"), (varE "i2")]) (lit (.i (2))))])]) (seq [])), (branch (op "Eq" (varE "next_num") (varE "next_3")) (seq [(assign ["i3"] [(op "Add" (varE "i3") (lit (.i (1))))]), (assign ["next_3"] [(op "Mult" (call "item" [(varE "ugly_nums"), (varE "i3")]) (lit (.i (3))))])]) (seq [])), (branch (op "Eq" (varE "next_num") (varE "next_5")) (seq [(assign ["i5"] [(op "Add" (varE "i5") (lit (.i (1))))]), (assign ["next_5"] [(op "Mult" (call "item" [(varE "ugly_nums"), (varE "i5")]) (lit (.i (5))))])]) (seq []))])), (ret (call "item" [(varE "ugly_nums"), (call "neg" [(lit (.i (1)))])]))]))
theorem p069_preserves (depth : Nat) : source p069 depth = target p069 depth :=
  link p069 depth
#print axioms p069_preserves

-- maths/hardy_ramanujanalgo.py :: exact_prime_factor_count
def p072 : Fn := routine ["n"] (fun _ =>
  (seq [(seq []), (assign ["count"] [(lit (.i (0)))]), (branch (op "Eq" (op "Mod" (varE "n") (lit (.i (2)))) (lit (.i (0)))) (seq [(assign ["count"] [(op "Add" (varE "count") (lit (.i (1))))]), (loop 1024 "$15.8" (op "Eq" (op "Mod" (varE "n") (lit (.i (2)))) (lit (.i (0)))) (seq [(assign ["n"] [(call "int" [(op "Div" (varE "n") (lit (.i (2))))])])]))]) (seq [])), (assign ["i"] [(lit (.i (3)))]), (loop 1024 "$22.4" (op "LtE" (varE "i") (call "int" [(call "math.sqrt" [(varE "n")])])) (seq [(branch (op "Eq" (op "Mod" (varE "n") (varE "i")) (lit (.i (0)))) (seq [(assign ["count"] [(op "Add" (varE "count") (lit (.i (1))))]), (loop 1024 "$25.12" (op "Eq" (op "Mod" (varE "n") (varE "i")) (lit (.i (0)))) (seq [(assign ["n"] [(call "int" [(op "Div" (varE "n") (varE "i"))])])]))]) (seq [])), (assign ["i"] [(op "Add" (varE "i") (lit (.i (2))))])])), (branch (op "Gt" (varE "n") (lit (.i (2)))) (seq [(assign ["count"] [(op "Add" (varE "count") (lit (.i (1))))])]) (seq [])), (ret (varE "count"))]))
theorem p072_preserves (depth : Nat) : source p072 depth = target p072 depth :=
  link p072 depth
#print axioms p072_preserves

-- bit_manipulation/is_power_of_two.py :: is_power_of_two
def p073 : Fn := routine ["number"] (fun _ =>
  (seq [(seq []), (branch (op "Lt" (varE "number") (lit (.i (0)))) (seq [(fail "ValueError")]) (seq [])), (ret (op "Eq" (op "BitAnd" (varE "number") (op "Sub" (varE "number") (lit (.i (1))))) (lit (.i (0)))))]))
theorem p073_preserves (depth : Nat) : source p073 depth = target p073 depth :=
  link p073 depth
#print axioms p073_preserves

-- maths/special_numbers/spy_number.py :: is_spy_number
def p074 : Fn := routine ["number"] (fun _ =>
  (seq [(seq []), (branch (call "not" [(call "isinstance" [(varE "number"),(lit (.str "int"))])]) (seq [(fail "TypeError")]) (seq [])), (branch (op "LtE" (varE "number") (lit (.i (0)))) (seq [(ret (lit (.b false)))]) (seq [])), (assign ["digit_sum"] [(lit (.i (0)))]), (assign ["digit_mul"] [(lit (.i (1)))]), (loop 1024 "$37.4" (op "Gt" (varE "number") (lit (.i (0)))) (seq [(assign ["digit"] [(op "Mod" (varE "number") (lit (.i (10))))]), (assign ["digit_sum"] [(op "Add" (varE "digit_sum") (varE "digit"))]), (assign ["digit_mul"] [(op "Mult" (varE "digit_mul") (varE "digit"))]), (assign ["number"] [(op "FloorDiv" (varE "number") (lit (.i (10))))])])), (ret (op "Eq" (varE "digit_sum") (varE "digit_mul")))]))
theorem p074_preserves (depth : Nat) : source p074 depth = target p074 depth :=
  link p074 depth
#print axioms p074_preserves

-- conversions/endianness.py :: swap_endianness_16
def p075 : Fn := routine ["value"] (fun _ =>
  (seq [(seq []), (branch (cond (op "Lt" (varE "value") (lit (.i (0)))) (op "Lt" (varE "value") (lit (.i (0)))) (op "Gt" (varE "value") (lit (.i (65535))))) (seq [(fail "ValueError")]) (seq [])), (ret (op "BitOr" (op "LShift" (op "BitAnd" (varE "value") (lit (.i (255)))) (lit (.i (8)))) (op "RShift" (op "BitAnd" (varE "value") (lit (.i (65280)))) (lit (.i (8))))))]))
theorem p075_preserves (depth : Nat) : source p075 depth = target p075 depth :=
  link p075 depth
#print axioms p075_preserves

-- divide_and_conquer/inversions.py :: count_inversions_bf
def p077 : Fn := routine ["arr"] (fun _ =>
  (seq [(seq []), (assign ["num_inversions"] [(lit (.i (0)))]), (assign ["n"] [(call "len" [(varE "arr")])]), (each 1024 "$35.4" "i" (call "range" [(op "Sub" (varE "n") (lit (.i (1))))]) (seq [(each 1024 "$36.8" "j" (call "range" [(op "Add" (varE "i") (lit (.i (1)))), (varE "n")]) (seq [(branch (op "Gt" (call "item" [(varE "arr"), (varE "i")]) (call "item" [(varE "arr"), (varE "j")])) (seq [(assign ["num_inversions"] [(op "Add" (varE "num_inversions") (lit (.i (1))))])]) (seq []))]))])), (ret (varE "num_inversions"))]))
theorem p077_preserves (depth : Nat) : source p077 depth = target p077 depth :=
  link p077 depth
#print axioms p077_preserves

-- maths/factorial.py :: factorial
def p078 : Fn := routine ["number"] (fun _ =>
  (seq [(seq []), (branch (call "not" [(call "isinstance" [(varE "number"),(lit (.str "int"))])]) (seq [(fail "ValueError")]) (seq [])), (branch (op "Lt" (varE "number") (lit (.i (0)))) (seq [(fail "ValueError")]) (seq [])), (assign ["value"] [(lit (.i (1)))]), (each 1024 "$33.4" "i" (call "range" [(lit (.i (1))), (op "Add" (varE "number") (lit (.i (1))))]) (seq [(assign ["value"] [(op "Mult" (varE "value") (varE "i"))])])), (ret (varE "value"))]))
theorem p078_preserves (depth : Nat) : source p078 depth = target p078 depth :=
  link p078 depth
#print axioms p078_preserves

-- bit_manipulation/count_number_of_one_bits.py :: get_set_bits_count_using_brian_kernighans_algorithm
def p079 : Fn := routine ["number"] (fun _ =>
  (seq [(seq []), (branch (op "Lt" (varE "number") (lit (.i (0)))) (seq [(fail "ValueError")]) (seq [])), (assign ["result"] [(lit (.i (0)))]), (loop 1024 "$29.4" (varE "number") (seq [(assign ["number"] [(op "BitAnd" (varE "number") (op "Sub" (varE "number") (lit (.i (1)))))]), (assign ["result"] [(op "Add" (varE "result") (lit (.i (1))))])])), (ret (varE "result"))]))
theorem p079_preserves (depth : Nat) : source p079 depth = target p079 depth :=
  link p079 depth
#print axioms p079_preserves

-- dynamic_programming/longest_increasing_subsequence_o_nlogn.py :: longest_increasing_subsequence_length
def p081Dep : Fn := routine ["v", "left", "right", "key"] (fun _ =>
  (seq [(loop 1024 "$11.4" (op "Gt" (op "Sub" (varE "right") (varE "left")) (lit (.i (1)))) (seq [(assign ["middle"] [(op "FloorDiv" (op "Add" (varE "left") (varE "right")) (lit (.i (2))))]), (branch (op "GtE" (call "item" [(varE "v"), (varE "middle")]) (varE "key")) (seq [(assign ["right"] [(varE "middle")])]) (seq [(assign ["left"] [(varE "middle")])]))])), (ret (varE "right"))]))
theorem p081Dep_preserves (depth : Nat) : source p081Dep depth = target p081Dep depth :=
  link p081Dep depth
#print axioms p081Dep_preserves
def p081With (dependency : List V → S) : Fn :=
  routine ["v"] (fun _ => (seq [(seq []), (branch (op "Eq" (call "len" [(varE "v")]) (lit (.i (0)))) (seq [(ret (lit (.i (0))))]) (seq [])), (assign ["tail"] [(op "Mult" (call "vec" [(lit (.i (0)))]) (call "len" [(varE "v")]))]), (assign ["length"] [(lit (.i (1)))]), (mutate (varE "tail") (some (lit (.i (0)))) (call "item" [(varE "v"), (lit (.i (0)))]) false), (each 1024 "$40.4" "i" (call "range" [(lit (.i (1))), (call "len" [(varE "v")])]) (seq [(branch (op "Lt" (call "item" [(varE "v"), (varE "i")]) (call "item" [(varE "tail"), (lit (.i (0)))])) (seq [(mutate (varE "tail") (some (lit (.i (0)))) (call "item" [(varE "v"), (varE "i")]) false)]) (seq [(branch (op "Gt" (call "item" [(varE "v"), (varE "i")]) (call "item" [(varE "tail"), (op "Sub" (varE "length") (lit (.i (1))))])) (seq [(mutate (varE "tail") (some (varE "length")) (call "item" [(varE "v"), (varE "i")]) false), (assign ["length"] [(op "Add" (varE "length") (lit (.i (1))))])]) (seq [(mutate (varE "tail") (some (readOnly dependency [(varE "tail"), (call "neg" [(lit (.i (1)))]), (op "Sub" (varE "length") (lit (.i (1)))), (call "item" [(varE "v"), (varE "i")])])) (call "item" [(varE "v"), (varE "i")]) false)]))]))])), (ret (varE "length"))]))
def p081 := p081With (target p081Dep 128)
theorem p081_preserves (depth : Nat) :
    source (p081With (source p081Dep 128)) depth = target p081 depth :=
  linked p081Dep p081With 128 depth
#print axioms p081_preserves

-- maths/special_numbers/polygonal_numbers.py :: polygonal_num
def p082 : Fn := routine ["num", "sides"] (fun _ =>
  (seq [(seq []), (branch (cond (op "Lt" (varE "num") (lit (.i (0)))) (op "Lt" (varE "num") (lit (.i (0)))) (op "Lt" (varE "sides") (lit (.i (3))))) (seq [(fail "ValueError")]) (seq [])), (ret (op "FloorDiv" (op "Sub" (op "Mult" (op "Sub" (varE "sides") (lit (.i (2)))) (op "Pow" (varE "num") (lit (.i (2))))) (op "Mult" (op "Sub" (varE "sides") (lit (.i (4)))) (varE "num"))) (lit (.i (2)))))]))
theorem p082_preserves (depth : Nat) : source p082 depth = target p082 depth :=
  link p082 depth
#print axioms p082_preserves

-- conversions/binary_to_gray_code.py :: binary_to_gray
def p083 : Fn := routine ["binary_number"] (fun _ =>
  (seq [(seq []), (branch (call "not" [(call "isinstance" [(varE "binary_number"),(lit (.str "int"))])]) (seq [(fail "TypeError")]) (seq [])), (branch (op "Lt" (varE "binary_number") (lit (.i (0)))) (seq [(fail "ValueError")]) (seq [])), (ret (op "BitXor" (varE "binary_number") (op "RShift" (varE "binary_number") (lit (.i (1))))))]))
theorem p083_preserves (depth : Nat) : source p083 depth = target p083 depth :=
  link p083 depth
#print axioms p083_preserves

-- maths/lucas_series.py :: dynamic_lucas_number
def p084 : Fn := routine ["n_th_number"] (fun _ =>
  (seq [(seq []), (branch (call "not" [(call "isinstance" [(varE "n_th_number"),(lit (.str "int"))])]) (seq [(fail "TypeError")]) (seq [])), (assign ["a", "b"] [(lit (.i (2))), (lit (.i (1)))]), (each 1024 "$53.4" "_" (call "range" [(varE "n_th_number")]) (seq [(assign ["a", "b"] [(varE "b"), (op "Add" (varE "a") (varE "b"))])])), (ret (varE "a"))]))
theorem p084_preserves (depth : Nat) : source p084 depth = target p084 depth :=
  link p084 depth
#print axioms p084_preserves

-- physics/hamiltonian.py :: classical_hamiltonian
def p087 : Fn := routine ["mass", "velocity", "potential_energy"] (fun _ =>
  (seq [(seq []), (branch (op "LtE" (varE "mass") (lit (.i (0)))) (seq [(fail "ValueError")]) (seq [])), (assign ["kinetic_energy"] [(op "Mult" (op "Mult" (lit (.f (Float.ofBits 4602678819172646912))) (varE "mass")) (op "Pow" (varE "velocity") (lit (.i (2)))))]), (ret (op "Add" (varE "kinetic_energy") (varE "potential_energy")))]))
theorem p087_preserves (depth : Nat) : source p087 depth = target p087 depth :=
  link p087 depth
#print axioms p087_preserves

-- maths/matrix_exponentiation.py :: simple_fibonacci
def p088 : Fn := routine ["n", "f1", "f2"] (fun _ =>
  (seq [(seq []), (branch (op "Eq" (varE "n") (lit (.i (1)))) (seq [(ret (varE "f1"))]) (branch (op "Eq" (varE "n") (lit (.i (2)))) (seq [(ret (varE "f2"))]) (seq []))), (assign ["n"] [(op "Sub" (varE "n") (lit (.i (2))))]), (loop 1024 "$93.4" (op "Gt" (varE "n") (lit (.i (0)))) (seq [(assign ["f2", "f1"] [(op "Add" (varE "f1") (varE "f2")), (varE "f2")]), (assign ["n"] [(op "Sub" (varE "n") (lit (.i (1))))])])), (ret (varE "f2"))]))
theorem p088_preserves (depth : Nat) : source p088 depth = target p088 depth :=
  link p088 depth
#print axioms p088_preserves

-- bit_manipulation/single_bit_manipulation_operations.py :: clear_bit
def p089 : Fn := routine ["number", "position"] (fun _ =>
  (seq [(seq []), (ret (op "BitAnd" (varE "number") (call "invert" [(op "LShift" (lit (.i (1))) (varE "position"))])))]))
theorem p089_preserves (depth : Nat) : source p089 depth = target p089 depth :=
  link p089 depth
#print axioms p089_preserves

-- maths/sum_of_arithmetic_series.py :: sum_of_ap_series
def p090 : Fn := routine ["a", "d", "n"] (fun _ =>
  (seq [(seq []), (branch (op "LtE" (varE "n") (lit (.i (0)))) (seq [(fail "ValueError")]) (seq [])), (ret (op "FloorDiv" (op "Mult" (varE "n") (op "Add" (op "Mult" (lit (.i (2))) (varE "a")) (op "Mult" (op "Sub" (varE "n") (lit (.i (1)))) (varE "d")))) (lit (.i (2)))))]))
theorem p090_preserves (depth : Nat) : source p090 depth = target p090 depth :=
  link p090 depth
#print axioms p090_preserves

-- maths/special_numbers/jacobsthal_number.py :: jacobsthal_sequence
def p095 : Fn := routine ["length"] (fun _ =>
  (seq [(seq []), (branch (cond (call "not" [(call "isinstance" [(varE "length"),(lit (.str "int"))])]) (call "not" [(call "isinstance" [(varE "length"),(lit (.str "int"))])]) (cond (call "isinstance" [(varE "length"),(lit (.str "bool"))]) (call "isinstance" [(varE "length"),(lit (.str "bool"))]) (op "Lt" (varE "length") (lit (.i (0)))))) (seq [(fail "ValueError")]) (seq [])), (assign ["sequence"] [(call "vec" [])]), (assign ["previous", "current"] [(lit (.i (0))), (lit (.i (1)))]), (each 1024 "$94.4" "_" (call "range" [(varE "length")]) (seq [(mutate (varE "sequence") none (varE "previous") false), (assign ["previous", "current"] [(varE "current"), (op "Add" (varE "current") (op "Mult" (lit (.i (2))) (varE "previous")))])])), (ret (varE "sequence"))]))
theorem p095_preserves (depth : Nat) : source p095 depth = target p095 depth :=
  link p095 depth
#print axioms p095_preserves

#eval IO.println ("@p001.0 " ++ display (target p001 128 [.i (0), .i (2), .f (Float.ofBits 4591870180066957722)]))
#eval IO.println ("@p001.1 " ++ display (target p001 128 [.i (4), .f (Float.ofBits 4602678819172646912), .f (Float.ofBits 4547007122018943789)]))
#eval IO.println ("@p001.2 " ++ display (target p001 128 [.i (16), .i (-4), .f (Float.ofBits 4562254508917369340)]))
#eval IO.println ("@p001.3 " ++ display (target p001 128 [.i (9), .i (2), .f (Float.ofBits 13800290266158863483)]))
#eval IO.println ("@p001.4 " ++ display (target p001 128 [.i (-256), .i (4), .f (Float.ofBits 4547007122018943789)]))

#eval IO.println ("@p002.0 " ++ display (target p002 128 [.i (7), .i (5)]))
#eval IO.println ("@p002.1 " ++ display (target p002 128 [.i (121), .i (11)]))

#eval IO.println ("@p003.0 " ++ display (target p003 128 [.i (0)]))
#eval IO.println ("@p003.1 " ++ display (target p003 128 [.i (1)]))
#eval IO.println ("@p003.2 " ++ display (target p003 128 [.i (2)]))
#eval IO.println ("@p003.3 " ++ display (target p003 128 [.i (4)]))
#eval IO.println ("@p003.4 " ++ display (target p003 128 [.i (6)]))
#eval IO.println ("@p003.5 " ++ display (target p003 128 [.i (8)]))
#eval IO.println ("@p003.6 " ++ display (target p003 128 [.i (17)]))
#eval IO.println ("@p003.7 " ++ display (target p003 128 [.i (64)]))

#eval IO.println ("@p004.0 " ++ display (target p004 128 [.i (45), .i (5)]))
#eval IO.println ("@p004.1 " ++ display (target p004 128 [.i (120), .i (15)]))
#eval IO.println ("@p004.2 " ++ display (target p004 128 [.i (90), .i (10)]))

#eval IO.println ("@p005.0 " ++ display (target p005 128 [.i (10), .i (5)]))
#eval IO.println ("@p005.1 " ++ display (target p005 128 [.i (10), .i (0)]))
#eval IO.println ("@p005.2 " ++ display (target p005 128 [.i (0), .i (10)]))
#eval IO.println ("@p005.3 " ++ display (target p005 128 [.i (10), .i (10)]))
#eval IO.println ("@p005.4 " ++ display (target p005 128 [.i (5), .i (2)]))
#eval IO.println ("@p005.5 " ++ display (target p005 128 [.i (5), .i (6)]))
#eval IO.println ("@p005.6 " ++ display (target p005 128 [.i (3), .i (5)]))
#eval IO.println ("@p005.7 " ++ display (target p005 128 [.i (-2), .i (3)]))

#eval IO.println ("@p006.0 " ++ display (target p006 128 [.i (1), .i (2), .i (10)]))
#eval IO.println ("@p006.1 " ++ display (target p006 128 [.i (1), .i (10), .i (5)]))
#eval IO.println ("@p006.2 " ++ display (target p006 128 [.i (0), .i (2), .i (10)]))
#eval IO.println ("@p006.3 " ++ display (target p006 128 [.i (1), .i (0), .i (10)]))
#eval IO.println ("@p006.4 " ++ display (target p006 128 [.i (1), .i (2), .i (0)]))
#eval IO.println ("@p006.5 " ++ display (target p006 128 [.i (-1), .i (2), .i (10)]))
#eval IO.println ("@p006.6 " ++ display (target p006 128 [.i (1), .i (-2), .i (10)]))
#eval IO.println ("@p006.7 " ++ display (target p006 128 [.i (1), .i (2), .i (-10)]))

#eval IO.println ("@p008.0 " ++ display (target p008 128 [.i (1), .i (0), .i (0), .i (1)]))
#eval IO.println ("@p008.1 " ++ display (target p008 128 [.i (1), .i (2), .i (1), .i (2)]))
#eval IO.println ("@p008.2 " ++ display (target p008 128 [.i (1), .i (2), .i (3), .i (4)]))
#eval IO.println ("@p008.3 " ++ display (target p008 128 [.i (10), .i (20), .i (30), .i (40)]))

#eval IO.println ("@p009.0 " ++ display (target p009 128 [.vec [0, 1, 3, 4]]))
#eval IO.println ("@p009.1 " ++ display (target p009 128 [.vec [4, 3, 1, 0]]))
#eval IO.println ("@p009.2 " ++ display (target p009 128 [.vec [-4, -3, -1, 0]]))
#eval IO.println ("@p009.3 " ++ display (target p009 128 [.vec [-2, 2, 1, 3, 0]]))
#eval IO.println ("@p009.4 " ++ display (target p009 128 [.vec [1, 3, 4, 5, 6]]))
#eval IO.println ("@p009.5 " ++ display (target p009 128 [.vec [6, 5, 4, 2, 1]]))
#eval IO.println ("@p009.6 " ++ display (target p009 128 [.vec [6, 1, 5, 3, 4]]))

#eval IO.println ("@p010.0 " ++ display (target p010 128 [.vec [0, 5, 7, 10, 15], .i (15), .i (1), .i (3)]))

#eval IO.println ("@p013.0 " ++ display (target p013 128 [.i (25)]))
#eval IO.println ("@p013.1 " ++ display (target p013 128 [.i (37)]))
#eval IO.println ("@p013.2 " ++ display (target p013 128 [.i (21)]))
#eval IO.println ("@p013.3 " ++ display (target p013 128 [.i (58)]))
#eval IO.println ("@p013.4 " ++ display (target p013 128 [.i (0)]))
#eval IO.println ("@p013.5 " ++ display (target p013 128 [.i (256)]))
#eval IO.println ("@p013.6 " ++ display (target p013 128 [.i (2550136832)]))
#eval IO.println ("@p013.7 " ++ display (target p013 128 [.i (-1)]))

#eval IO.println ("@p014.0 " ++ display (target p014 128 [.i (3)]))
#eval IO.println ("@p014.1 " ++ display (target p014 128 [.i (5)]))
#eval IO.println ("@p014.2 " ++ display (target p014 128 [.i (10)]))

#eval IO.println ("@p015.0 " ++ display (target p015 128 [.i (3), .i (2)]))
#eval IO.println ("@p015.1 " ++ display (target p015 128 [.i (5), .i (3)]))
#eval IO.println ("@p015.2 " ++ display (target p015 128 [.i (2), .i (5)]))
#eval IO.println ("@p015.3 " ++ display (target p015 128 [.i (7), .i (0)]))

#eval IO.println ("@p016.0 " ++ display (target p016 128 [.i (10), .i (5)]))
#eval IO.println ("@p016.1 " ++ display (target p016 128 [.i (6), .i (3)]))
#eval IO.println ("@p016.2 " ++ display (target p016 128 [.i (20), .i (5)]))
#eval IO.println ("@p016.3 " ++ display (target p016 128 [.i (52), .i (5)]))
#eval IO.println ("@p016.4 " ++ display (target p016 128 [.i (0), .i (0)]))
#eval IO.println ("@p016.5 " ++ display (target p016 128 [.i (-4), .i (-5)]))

#eval IO.println ("@p017.0 " ++ display (target p017 128 [.vec [1, 5, 5, 10], .i (1)]))
#eval IO.println ("@p017.1 " ++ display (target p017 128 [.vec [1, 5, 5, 10], .i (5)]))
#eval IO.println ("@p017.2 " ++ display (target p017 128 [.vec [1, 5, 5, 10], .i (100)]))
#eval IO.println ("@p017.3 " ++ display (target p017 128 [.vec [1, 5, 5, 10], .i (10)]))

#eval IO.println ("@p018.0 " ++ display (target p018 128 [.f (Float.ofBits 4611686018427387904)]))
#eval IO.println ("@p018.1 " ++ display (target p018 128 [.f (Float.ofBits 0)]))
#eval IO.println ("@p018.2 " ++ display (target p018 128 [.f (Float.ofBits 4617315517961601024)]))

#eval IO.println ("@p019.0 " ++ display (target p019 128 [.i (-1)]))
#eval IO.println ("@p019.1 " ++ display (target p019 128 [.i (0)]))
#eval IO.println ("@p019.2 " ++ display (target p019 128 [.i (1)]))
#eval IO.println ("@p019.3 " ++ display (target p019 128 [.i (2)]))
#eval IO.println ("@p019.4 " ++ display (target p019 128 [.i (6)]))
#eval IO.println ("@p019.5 " ++ display (target p019 128 [.i (12)]))
#eval IO.println ("@p019.6 " ++ display (target p019 128 [.i (7)]))
#eval IO.println ("@p019.7 " ++ display (target p019 128 [.i (28)]))

#eval IO.println ("@p020.0 " ++ display (target p020 128 [.i (5)]))
#eval IO.println ("@p020.1 " ++ display (target p020 128 [.i (1)]))
#eval IO.println ("@p020.2 " ++ display (target p020 128 [.f (Float.ofBits 4609884578576439706)]))
#eval IO.println ("@p020.3 " ++ display (target p020 128 [.i (0)]))
#eval IO.println ("@p020.4 " ++ display (target p020 128 [.i (-1)]))

#eval IO.println ("@p024.0 " ++ display (target p024 128 [.i (2), .i (15), .i (3)]))
#eval IO.println ("@p024.1 " ++ display (target p024 128 [.i (5), .i (1), .i (30)]))

#eval IO.println ("@p025.0 " ++ display (target p025 128 [.i (0), .i (20)]))

#eval IO.println ("@p027.0 " ++ display (target p027 128 [.vec [0, 5, 3, 2, 2]]))
#eval IO.println ("@p027.1 " ++ display (target p027 128 [.vec []]))
#eval IO.println ("@p027.2 " ++ display (target p027 128 [.vec [-2, -5, -45]]))

#eval IO.println ("@p028.0 " ++ display (target p028 128 [.i (5), .i (2)]))
#eval IO.println ("@p028.1 " ++ display (target p028 128 [.i (7), .i (3)]))

#eval IO.println ("@p029.0 " ++ display (target p029 128 [.i (7), .vec [2, 3, 1, 2, 4, 3]]))
#eval IO.println ("@p029.1 " ++ display (target p029 128 [.i (7), .vec [2, 3, -1, 2, 4, -3]]))
#eval IO.println ("@p029.2 " ++ display (target p029 128 [.i (11), .vec [1, 1, 1, 1, 1, 1, 1, 1]]))
#eval IO.println ("@p029.3 " ++ display (target p029 128 [.i (10), .vec [1, 2, 3, 4, 5, 6, 7]]))
#eval IO.println ("@p029.4 " ++ display (target p029 128 [.i (5), .vec [1, 1, 1, 1, 1, 5]]))
#eval IO.println ("@p029.5 " ++ display (target p029 128 [.i (0), .vec []]))
#eval IO.println ("@p029.6 " ++ display (target p029 128 [.i (0), .vec [1, 2, 3]]))
#eval IO.println ("@p029.7 " ++ display (target p029 128 [.i (10), .vec [10, 20, 30]]))

#eval IO.println ("@p030.0 " ++ display (target p030 128 [.i (27)]))
#eval IO.println ("@p030.1 " ++ display (target p030 128 [.i (4)]))

#eval IO.println ("@p031.0 " ++ display (target p031 128 [.i (2), .i (100), .i (5)]))
#eval IO.println ("@p031.1 " ++ display (target p031 128 [.f (Float.ofBits 4602678819172646912), .i (273), .f (Float.ofBits 4571261708172110332)]))
#eval IO.println ("@p031.2 " ++ display (target p031 128 [.i (3), .f (Float.ofBits 13825330280087043441), .f (Float.ofBits 4627307879634829312)]))

#eval IO.println ("@p032.0 " ++ display (target p032 128 [.i (0), .i (0)]))
#eval IO.println ("@p032.1 " ++ display (target p032 128 [.i (0), .i (1)]))
#eval IO.println ("@p032.2 " ++ display (target p032 128 [.i (1), .i (0)]))
#eval IO.println ("@p032.3 " ++ display (target p032 128 [.i (1), .i (1)]))

#eval IO.println ("@p036.0 " ++ display (target p036 128 [.i (1)]))
#eval IO.println ("@p036.1 " ++ display (target p036 128 [.i (3)]))
#eval IO.println ("@p036.2 " ++ display (target p036 128 [.i (-1)]))

#eval IO.println ("@p037.0 " ++ display (target p037 128 [.i (1), .i (-1)]))
#eval IO.println ("@p037.1 " ++ display (target p037 128 [.i (1), .i (1)]))
#eval IO.println ("@p037.2 " ++ display (target p037 128 [.i (1000000000000000000000000000), .i (-1000000000000000000000000000)]))
#eval IO.println ("@p037.3 " ++ display (target p037 128 [.i (-1000000000000000000000000000), .i (1000000000000000000000000000)]))
#eval IO.println ("@p037.4 " ++ display (target p037 128 [.i (50), .i (278)]))
#eval IO.println ("@p037.5 " ++ display (target p037 128 [.i (0), .i (2)]))
#eval IO.println ("@p037.6 " ++ display (target p037 128 [.i (2), .i (0)]))

#eval IO.println ("@p038.0 " ++ display (target p038 128 [.f (Float.ofBits 4591870180066957722)]))
#eval IO.println ("@p038.1 " ++ display (target p038 128 [.i (-1)]))

#eval IO.println ("@p040.0 " ++ display (target p040 128 [.vec [2, 7, 11, 15], .i (9)]))
#eval IO.println ("@p040.1 " ++ display (target p040 128 [.vec [15, 2, 11, 7], .i (13)]))
#eval IO.println ("@p040.2 " ++ display (target p040 128 [.vec [2, 7, 11, 15], .i (17)]))
#eval IO.println ("@p040.3 " ++ display (target p040 128 [.vec [7, 15, 11, 2], .i (18)]))
#eval IO.println ("@p040.4 " ++ display (target p040 128 [.vec [2, 7, 11, 15], .i (26)]))
#eval IO.println ("@p040.5 " ++ display (target p040 128 [.vec [2, 7, 11, 15], .i (8)]))

#eval IO.println ("@p042.0 " ++ display (target p042 128 [.i (900), .f (Float.ofBits 4612811918334230528), .f (Float.ofBits 4587366580439587226), .f (Float.ofBits 4600877379321698714)]))
#eval IO.println ("@p042.1 " ++ display (target p042 128 [.i (450), .f (Float.ofBits 4615874366080842465), .f (Float.ofBits 4590284912998123307), .f (Float.ofBits 4597454643604897137)]))
#eval IO.println ("@p042.2 " ++ display (target p042 128 [.i (234), .f (Float.ofBits 13840124604862955520), .f (Float.ofBits 4599075939470750515), .f (Float.ofBits 4601597955262077993)]))
#eval IO.println ("@p042.3 " ++ display (target p042 128 [.i (-90), .i (2), .f (Float.ofBits 4586646004499207946), .i (1)]))
#eval IO.println ("@p042.4 " ++ display (target p042 128 [.i (0), .i (2), .f (Float.ofBits 13824249416176474522), .i (-2)]))

#eval IO.println ("@p044.0 " ++ display (target p044 128 [.vec [0]]))
#eval IO.println ("@p044.1 " ++ display (target p044 128 [.vec [4, 1, 3, 2]]))
#eval IO.println ("@p044.2 " ++ display (target p044 128 [.vec [2, 70, 6, 50, 20, 8, 4, 0]]))
#eval IO.println ("@p044.3 " ++ display (target p044 128 [.vec [-20, 0, 30, 15]]))
#eval IO.println ("@p044.4 " ++ display (target p044 128 [.vec []]))

#eval IO.println ("@p045.0 " ++ display (target p045 128 [.vec [0, 5, 1, 11]]))
#eval IO.println ("@p045.1 " ++ display (target p045 128 [.vec [3, -10, -2]]))
#eval IO.println ("@p045.2 " ++ display (target p045 128 [.vec []]))

#eval IO.println ("@p046.0 " ++ display (target p046 128 [.i (0), .i (0)]))
#eval IO.println ("@p046.1 " ++ display (target p046 128 [.i (0), .i (1)]))
#eval IO.println ("@p046.2 " ++ display (target p046 128 [.i (1), .i (0)]))
#eval IO.println ("@p046.3 " ++ display (target p046 128 [.i (1), .i (1)]))

#eval IO.println ("@p047.0 " ++ display (target p047 128 [.i (0)]))
#eval IO.println ("@p047.1 " ++ display (target p047 128 [.i (1)]))
#eval IO.println ("@p047.2 " ++ display (target p047 128 [.i (2)]))
#eval IO.println ("@p047.3 " ++ display (target p047 128 [.i (3)]))
#eval IO.println ("@p047.4 " ++ display (target p047 128 [.i (1023)]))
#eval IO.println ("@p047.5 " ++ display (target p047 128 [.i (-1)]))

#eval IO.println ("@p048.0 " ++ display (target p048 128 [.i (8)]))
#eval IO.println ("@p048.1 " ++ display (target p048 128 [.i (-1)]))
#eval IO.println ("@p048.2 " ++ display (target p048 128 [.f (Float.ofBits 4620693217682128896)]))

#eval IO.println ("@p049.0 " ++ display (target p049 128 [.i (0), .i (0)]))
#eval IO.println ("@p049.1 " ++ display (target p049 128 [.i (0), .i (1)]))
#eval IO.println ("@p049.2 " ++ display (target p049 128 [.i (1), .i (0)]))
#eval IO.println ("@p049.3 " ++ display (target p049 128 [.i (1), .i (1)]))
#eval IO.println ("@p049.4 " ++ display (target p049 128 [.f (Float.ofBits 0), .f (Float.ofBits 0)]))
#eval IO.println ("@p049.5 " ++ display (target p049 128 [.i (0), .i (-7)]))

#eval IO.println ("@p052.0 " ++ display (target p052 128 [.i (1)]))
#eval IO.println ("@p052.1 " ++ display (target p052 128 [.i (4)]))
#eval IO.println ("@p052.2 " ++ display (target p052 128 [.i (9)]))
#eval IO.println ("@p052.3 " ++ display (target p052 128 [.i (15)]))
#eval IO.println ("@p052.4 " ++ display (target p052 128 [.i (40)]))
#eval IO.println ("@p052.5 " ++ display (target p052 128 [.i (100)]))
#eval IO.println ("@p052.6 " ++ display (target p052 128 [.i (101)]))
#eval IO.println ("@p052.7 " ++ display (target p052 128 [.b true]))

#eval IO.println ("@p053.0 " ++ display (target p053 128 [.i (3), .i (4)]))
#eval IO.println ("@p053.1 " ++ display (target p053 128 [.i (2), .i (0)]))
#eval IO.println ("@p053.2 " ++ display (target p053 128 [.i (2), .i (-1)]))
#eval IO.println ("@p053.3 " ++ display (target p053 128 [.i (0), .i (0)]))
#eval IO.println ("@p053.4 " ++ display (target p053 128 [.i (0), .i (1)]))
#eval IO.println ("@p053.5 " ++ display (target p053 128 [.i (5), .i (6)]))
#eval IO.println ("@p053.6 " ++ display (target p053 128 [.i (23), .i (12)]))

#eval IO.println ("@p054.0 " ++ display (target p054 128 [.i (100), .i (2)]))
#eval IO.println ("@p054.1 " ++ display (target p054 128 [.i (273), .i (12)]))

#eval IO.println ("@p056.0 " ++ display (target p056 128 [.i (-10)]))
#eval IO.println ("@p056.1 " ++ display (target p056 128 [.i (10)]))
#eval IO.println ("@p056.2 " ++ display (target p056 128 [.i (0)]))
#eval IO.println ("@p056.3 " ++ display (target p056 128 [.f (Float.ofBits 13849835491559473152)]))
#eval IO.println ("@p056.4 " ++ display (target p056 128 [.f (Float.ofBits 4626463454704697344)]))
#eval IO.println ("@p056.5 " ++ display (target p056 128 [.f (Float.ofBits 13740701229962882445)]))
#eval IO.println ("@p056.6 " ++ display (target p056 128 [.f (Float.ofBits 4517329193108106637)]))
#eval IO.println ("@p056.7 " ++ display (target p056 128 [.vec []]))

#eval IO.println ("@p057.0 " ++ display (target p057 128 [.vec [1, 1, 2, 2, 3]]))
#eval IO.println ("@p057.1 " ++ display (target p057 128 [.vec [4, 5, 4, 6, 6]]))
#eval IO.println ("@p057.2 " ++ display (target p057 128 [.vec [7]]))
#eval IO.println ("@p057.3 " ++ display (target p057 128 [.vec [10, 20, 10]]))
#eval IO.println ("@p057.4 " ++ display (target p057 128 [.vec []]))

#eval IO.println ("@p058.0 " ++ display (target p058 128 [.i (0), .i (0)]))
#eval IO.println ("@p058.1 " ++ display (target p058 128 [.i (0), .i (1)]))
#eval IO.println ("@p058.2 " ++ display (target p058 128 [.i (1), .i (0)]))
#eval IO.println ("@p058.3 " ++ display (target p058 128 [.i (1), .i (1)]))

#eval IO.println ("@p059.0 " ++ display (target p059 128 [.i (3)]))
#eval IO.println ("@p059.1 " ++ display (target p059 128 [.i (1)]))
#eval IO.println ("@p059.2 " ++ display (target p059 128 [.i (-7)]))

#eval IO.println ("@p061.0 " ++ display (target p061 128 [.i (0)]))
#eval IO.println ("@p061.1 " ++ display (target p061 128 [.i (5)]))
#eval IO.println ("@p061.2 " ++ display (target p061 128 [.i (36)]))
#eval IO.println ("@p061.3 " ++ display (target p061 128 [.i (8)]))
#eval IO.println ("@p061.4 " ++ display (target p061 128 [.i (-18)]))
#eval IO.println ("@p061.5 " ++ display (target p061 128 [.f (Float.ofBits 4608308318706860032)]))

#eval IO.println ("@p063.0 " ++ display (target p063 128 [.vec [4, 3, 5, 2, 1, 7]]))
#eval IO.println ("@p063.1 " ++ display (target p063 128 [.vec [1, 2, 3, 4]]))
#eval IO.println ("@p063.2 " ++ display (target p063 128 [.vec [4, 5, 5, 2, 3]]))
#eval IO.println ("@p063.3 " ++ display (target p063 128 [.vec [6, 11, 12, 4, 1, 5]]))
#eval IO.println ("@p063.4 " ++ display (target p063 128 [.vec [5, 0, 4, 3]]))
#eval IO.println ("@p063.5 " ++ display (target p063 128 [.vec [5, 4, 3, 2, 1]]))
#eval IO.println ("@p063.6 " ++ display (target p063 128 [.vec [1, 2, 3, 4, 5]]))
#eval IO.println ("@p063.7 " ++ display (target p063 128 [.vec [1, 2, 8, 7, 6]]))

#eval IO.println ("@p064.0 " ++ display (target p064 128 [.f (Float.ofBits 4596734067664517857)]))

#eval IO.println ("@p066.0 " ++ display (target p066 128 [.i (15)]))
#eval IO.println ("@p066.1 " ++ display (target p066 128 [.i (13)]))
#eval IO.println ("@p066.2 " ++ display (target p066 128 [.i (-7)]))
#eval IO.println ("@p066.3 " ++ display (target p066 128 [.i (0)]))

#eval IO.println ("@p067.0 " ++ display (target p067 128 [.vec [1, 0, 1, 1, 0]]))
#eval IO.println ("@p067.1 " ++ display (target p067 128 [.vec [1, 1, 1, 1, 1]]))
#eval IO.println ("@p067.2 " ++ display (target p067 128 [.vec [1, 0, 1, 1, 0]]))
#eval IO.println ("@p067.3 " ++ display (target p067 128 [.vec []]))
#eval IO.println ("@p067.4 " ++ display (target p067 128 [.vec [1, 2, 1]]))

#eval IO.println ("@p068.0 " ++ display (target p068 128 [.i (0), .i (0)]))
#eval IO.println ("@p068.1 " ++ display (target p068 128 [.i (0), .i (1)]))
#eval IO.println ("@p068.2 " ++ display (target p068 128 [.i (1), .i (0)]))
#eval IO.println ("@p068.3 " ++ display (target p068 128 [.i (1), .i (1)]))

#eval IO.println ("@p069.0 " ++ display (target p069 128 [.i (100)]))
#eval IO.println ("@p069.1 " ++ display (target p069 128 [.i (0)]))
#eval IO.println ("@p069.2 " ++ display (target p069 128 [.i (20)]))
#eval IO.println ("@p069.3 " ++ display (target p069 128 [.i (-5)]))
#eval IO.println ("@p069.4 " ++ display (target p069 128 [.f (Float.ofBits 13841250504769798144)]))

#eval IO.println ("@p072.0 " ++ display (target p072 128 [.i (51242183)]))

#eval IO.println ("@p073.0 " ++ display (target p073 128 [.i (0)]))
#eval IO.println ("@p073.1 " ++ display (target p073 128 [.i (1)]))
#eval IO.println ("@p073.2 " ++ display (target p073 128 [.i (2)]))
#eval IO.println ("@p073.3 " ++ display (target p073 128 [.i (4)]))
#eval IO.println ("@p073.4 " ++ display (target p073 128 [.i (6)]))
#eval IO.println ("@p073.5 " ++ display (target p073 128 [.i (8)]))
#eval IO.println ("@p073.6 " ++ display (target p073 128 [.i (17)]))
#eval IO.println ("@p073.7 " ++ display (target p073 128 [.i (1024)]))

#eval IO.println ("@p074.0 " ++ display (target p074 128 [.i (-1)]))
#eval IO.println ("@p074.1 " ++ display (target p074 128 [.i (0)]))
#eval IO.println ("@p074.2 " ++ display (target p074 128 [.i (22)]))
#eval IO.println ("@p074.3 " ++ display (target p074 128 [.i (1124)]))
#eval IO.println ("@p074.4 " ++ display (target p074 128 [.i (124)]))
#eval IO.println ("@p074.5 " ++ display (target p074 128 [.f (Float.ofBits 4617315517961601024)]))

#eval IO.println ("@p075.0 " ++ display (target p075 128 [.i (4660)]))
#eval IO.println ("@p075.1 " ++ display (target p075 128 [.i (43981)]))
#eval IO.println ("@p075.2 " ++ display (target p075 128 [.i (0)]))
#eval IO.println ("@p075.3 " ++ display (target p075 128 [.i (65535)]))

#eval IO.println ("@p077.0 " ++ display (target p077 128 [.vec [1, 4, 2, 4, 1]]))
#eval IO.println ("@p077.1 " ++ display (target p077 128 [.vec [1, 1, 2, 4, 4]]))
#eval IO.println ("@p077.2 " ++ display (target p077 128 [.vec []]))

#eval IO.println ("@p078.0 " ++ display (target p078 128 [.i (0)]))
#eval IO.println ("@p078.1 " ++ display (target p078 128 [.i (1)]))
#eval IO.println ("@p078.2 " ++ display (target p078 128 [.i (5)]))
#eval IO.println ("@p078.3 " ++ display (target p078 128 [.f (Float.ofBits 4591870180066957722)]))
#eval IO.println ("@p078.4 " ++ display (target p078 128 [.i (-1)]))

#eval IO.println ("@p079.0 " ++ display (target p079 128 [.i (25)]))
#eval IO.println ("@p079.1 " ++ display (target p079 128 [.i (37)]))
#eval IO.println ("@p079.2 " ++ display (target p079 128 [.i (21)]))
#eval IO.println ("@p079.3 " ++ display (target p079 128 [.i (58)]))
#eval IO.println ("@p079.4 " ++ display (target p079 128 [.i (0)]))
#eval IO.println ("@p079.5 " ++ display (target p079 128 [.i (256)]))
#eval IO.println ("@p079.6 " ++ display (target p079 128 [.i (-1)]))
#eval IO.println ("@p079.7 " ++ display (target p079 128 [.i (1023)]))

#eval IO.println ("@p081.0 " ++ display (target p081 128 [.vec [2, 5, 3, 7, 11, 8, 10, 13, 6]]))
#eval IO.println ("@p081.1 " ++ display (target p081 128 [.vec []]))
#eval IO.println ("@p081.2 " ++ display (target p081 128 [.vec [0, 8, 4, 12, 2, 10, 6, 14, 1, 9, 5, 13, 3, 11, 7, 15]]))
#eval IO.println ("@p081.3 " ++ display (target p081 128 [.vec [5, 4, 3, 2, 1]]))

#eval IO.println ("@p082.0 " ++ display (target p082 128 [.i (0), .i (3)]))
#eval IO.println ("@p082.1 " ++ display (target p082 128 [.i (3), .i (3)]))
#eval IO.println ("@p082.2 " ++ display (target p082 128 [.i (5), .i (4)]))
#eval IO.println ("@p082.3 " ++ display (target p082 128 [.i (2), .i (5)]))
#eval IO.println ("@p082.4 " ++ display (target p082 128 [.i (-1), .i (0)]))
#eval IO.println ("@p082.5 " ++ display (target p082 128 [.i (0), .i (2)]))

#eval IO.println ("@p083.0 " ++ display (target p083 128 [.i (0)]))
#eval IO.println ("@p083.1 " ++ display (target p083 128 [.i (1)]))
#eval IO.println ("@p083.2 " ++ display (target p083 128 [.i (2)]))
#eval IO.println ("@p083.3 " ++ display (target p083 128 [.i (3)]))
#eval IO.println ("@p083.4 " ++ display (target p083 128 [.i (4)]))
#eval IO.println ("@p083.5 " ++ display (target p083 128 [.i (7)]))
#eval IO.println ("@p083.6 " ++ display (target p083 128 [.i (10)]))
#eval IO.println ("@p083.7 " ++ display (target p083 128 [.i (15)]))

#eval IO.println ("@p084.0 " ++ display (target p084 128 [.i (1)]))
#eval IO.println ("@p084.1 " ++ display (target p084 128 [.i (20)]))
#eval IO.println ("@p084.2 " ++ display (target p084 128 [.i (0)]))
#eval IO.println ("@p084.3 " ++ display (target p084 128 [.i (25)]))
#eval IO.println ("@p084.4 " ++ display (target p084 128 [.f (Float.ofBits 13832806255468478464)]))

#eval IO.println ("@p087.0 " ++ display (target p087 128 [.i (2), .i (3), .i (5)]))
#eval IO.println ("@p087.1 " ++ display (target p087 128 [.i (1), .i (0), .i (10)]))
#eval IO.println ("@p087.2 " ++ display (target p087 128 [.i (2), .i (-4), .i (0)]))
#eval IO.println ("@p087.3 " ++ display (target p087 128 [.i (-1), .i (2), .i (5)]))

#eval IO.println ("@p088.0 " ++ display (target p088 128 [.i (1), .i (5), .i (6)]))
#eval IO.println ("@p088.1 " ++ display (target p088 128 [.i (2), .i (10), .i (11)]))
#eval IO.println ("@p088.2 " ++ display (target p088 128 [.i (13), .i (0), .i (1)]))
#eval IO.println ("@p088.3 " ++ display (target p088 128 [.i (10), .i (5), .i (9)]))
#eval IO.println ("@p088.4 " ++ display (target p088 128 [.i (9), .i (2), .i (3)]))

#eval IO.println ("@p089.0 " ++ display (target p089 128 [.i (18), .i (1)]))
#eval IO.println ("@p089.1 " ++ display (target p089 128 [.i (0), .i (5)]))

#eval IO.println ("@p090.0 " ++ display (target p090 128 [.i (1), .i (1), .i (5)]))
#eval IO.println ("@p090.1 " ++ display (target p090 128 [.i (2), .i (3), .i (4)]))
#eval IO.println ("@p090.2 " ++ display (target p090 128 [.i (5), .i (0), .i (3)]))
#eval IO.println ("@p090.3 " ++ display (target p090 128 [.i (1), .i (2), .i (1)]))
#eval IO.println ("@p090.4 " ++ display (target p090 128 [.i (1), .i (-1), .i (5)]))
#eval IO.println ("@p090.5 " ++ display (target p090 128 [.i (1), .i (1), .i (-5)]))
#eval IO.println ("@p090.6 " ++ display (target p090 128 [.i (1), .i (1), .i (0)]))

#eval IO.println ("@p095.0 " ++ display (target p095 128 [.i (0)]))
#eval IO.println ("@p095.1 " ++ display (target p095 128 [.i (1)]))
#eval IO.println ("@p095.2 " ++ display (target p095 128 [.i (11)]))
#eval IO.println ("@p095.3 " ++ display (target p095 128 [.i (-3)]))
#eval IO.println ("@p095.4 " ++ display (target p095 128 [.f (Float.ofBits 4616189618054758400)]))
