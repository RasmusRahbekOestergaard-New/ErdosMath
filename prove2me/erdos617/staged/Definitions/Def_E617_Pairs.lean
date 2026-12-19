import Mathlib
import Definitions.Def_E617_Tools

open Finset

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace Erdos617

variable {V : Type*} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- The set `N` without `p` and `q`. -/
def rest2 (N : Finset V) (p q : V) : Finset V := (N.erase p).erase q

end Erdos617
