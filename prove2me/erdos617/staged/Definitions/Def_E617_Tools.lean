import Mathlib
import Definitions.Def_E617_Basic

open Finset

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace Erdos617

variable {V : Type*} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- Neighbours of `v` in `W`. -/
def nb (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) (W : Finset V) : Finset V :=
  (W.erase v).filter (G.Adj v)

/-- Non-neighbours of `v` in `W`, other than `v`. -/
def nn (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) (W : Finset V) : Finset V :=
  (W.erase v).filter (fun w => ¬ G.Adj v w)

end Erdos617
