import PyLean.Extended
open PyLean.Machine PyLean.Py
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
namespace PyLean.Names

def d0625 : Fn := routineE ["name"] (fun _ => (seq [(ret (call "not" [(callE "startswith" [(varE "name"), (lit (.str "_"))])]))]))
abbrev d0625Src := source d0625
theorem d0625_preserves (depth : Nat) : d0625Src depth = target d0625 depth :=
  link d0625 depth
def d0655 : Fn := routineE ["name"] (fun _ => (seq [(ret (cond (callE "startswith" [(varE "name"), (lit (.str "_"))]) (call "not" [(callE "startswith" [(varE "name"), (lit (.str "__"))])]) (callE "startswith" [(varE "name"), (lit (.str "_"))])))]))
abbrev d0655Src := source d0655
theorem d0655_preserves (depth : Nat) : d0655Src depth = target d0655 depth :=
  link d0655 depth

end PyLean.Names
