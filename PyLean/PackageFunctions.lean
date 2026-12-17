import PyLean.Packages
open PyLean.Machine PyLean.Py
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
namespace PyLean.Frontier
def b0x04bf240b9a2f548 : Fn := routineE ["s"] (fun _ => (seq [(ret (packageCall "replace" [(packageCall "replace" [(packageCall "replace" [(packageCall "replace" [(packageCall "replace" [(varE "s"), (lit (.str "&")), (lit (.str "&amp;"))]), (lit (.str ">")), (lit (.str "&gt;"))]), (lit (.str "<")), (lit (.str "&lt;"))]), (lit (.str "'")), (lit (.str "&#39;"))]), (lit (.str "\"")), (lit (.str "&#34;"))]))]))
abbrev b0x04bf240b9a2f548Src := source b0x04bf240b9a2f548
theorem b0x04bf240b9a2f548_preserves (depth : Nat) : b0x04bf240b9a2f548Src depth = target b0x04bf240b9a2f548 depth :=
  link b0x04bf240b9a2f548 depth
#print axioms b0x04bf240b9a2f548_preserves

def b1xaf0b7a074754bbe : Fn := routineE ["attr_name", "value_var", "has_on_setattr"] (fun _ => (seq [(seq []), (ret (binE "Add" (binE "Add" (binE "Add" (binE "Add" (binE "Add" (lit (.str "")) (lit (.str "_setattr('"))) (callE "str" [(varE "attr_name")])) (lit (.str "', "))) (callE "str" [(varE "value_var")])) (lit (.str ")"))))]))
abbrev b1xaf0b7a074754bbeSrc := source b1xaf0b7a074754bbe
theorem b1xaf0b7a074754bbe_preserves (depth : Nat) : b1xaf0b7a074754bbeSrc depth = target b1xaf0b7a074754bbe depth :=
  link b1xaf0b7a074754bbe depth
#print axioms b1xaf0b7a074754bbe_preserves

def b2x394305dc19398f3 : Fn := routineE ["n"] (fun _ => (seq [(seq []), (branch (binE "Lt" (varE "n") (lit (.i (0)))) (seq [(fail "ValueError")]) (seq [])), (seq [(assign ["sf"] [(lit (.i (1)))]), (assign ["adj"] [(varE "sf")])]), (.branch active (eachE 1024 "$21.4" "i" (call "range" [(binE "Add" (varE "n") (lit (.i (1))))]) (seq [(assign ["sf"] [(binE "Add" (binE "Mult" (varE "sf") (varE "i")) (varE "adj"))]), (assign ["adj"] [(call "neg" [(varE "adj")])])])) (.step id)), (ret (varE "sf"))]))
abbrev b2x394305dc19398f3Src := source b2x394305dc19398f3
theorem b2x394305dc19398f3_preserves (depth : Nat) : b2x394305dc19398f3Src depth = target b2x394305dc19398f3 depth :=
  link b2x394305dc19398f3 depth
#print axioms b2x394305dc19398f3_preserves

def b3xea23deb5643803b : Fn := routineE ["value", "is_filename"] (fun _ => (seq [(seq []), (branch (lazyBool true (varE "value") (cond (binE "Eq" (lookupE (varE "value") (lit (.i (0)))) (lookupE (varE "value") (call "neg" [(lit (.i (1)))]))) (binE "Eq" (lookupE (varE "value") (call "neg" [(lit (.i (1)))])) (lit (.str "\""))) (lit (.b false)))) (seq [(assign ["value"] [(callE "slice" [(varE "value"), (lit (.i (1))), (call "neg" [(lit (.i (1)))]), (lit (.nil))])]), (branch (lazyBool false (call "not" [(varE "is_filename")]) (binE "NotEq" (callE "slice" [(varE "value"), (lit (.nil)), (lit (.i (2))), (lit (.nil))]) (lit (.str "\\\\")))) (seq [(ret (packageCall "replace" [(packageCall "replace" [(varE "value"), (lit (.str "\\\\")), (lit (.str "\\"))]), (lit (.str "\\\"")), (lit (.str "\""))]))]) (seq []))]) (seq [])), (ret (varE "value"))]))
abbrev b3xea23deb5643803bSrc := source b3xea23deb5643803b
theorem b3xea23deb5643803b_preserves (depth : Nat) : b3xea23deb5643803bSrc depth = target b3xea23deb5643803b depth :=
  link b3xea23deb5643803b depth
#print axioms b3xea23deb5643803b_preserves
end PyLean.Frontier
