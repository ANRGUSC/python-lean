import PyLean.Patched
open PyLean.Heft

theorem broad_false : ¬ ∀ i, Valid i → HasFeasible i → Optimal i (Python.decision i) :=
  refutation

theorem refined (i : Input) (v : Valid i) (_ : HasFeasible i) (u : Unrestricted i) :
    Optimal i (Python.decision i) := source_optimal i v u
#print axioms broad_false
#print axioms refined
