import PyLean.Patched
open PyLean.Heft

theorem broad (i : Input) (v : Valid i) (f : HasFeasible i) :
    Optimal i (Patched.source i) := Patched.source_minimum i v f
#print axioms broad
