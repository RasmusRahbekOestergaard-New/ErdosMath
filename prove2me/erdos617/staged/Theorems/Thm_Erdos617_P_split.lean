import Mathlib
import Definitions.Def_E617_Tools

open Finset
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
open Erdos617
variable {V : Type*} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

theorem Erdos617.P_split {v : V} {W : Finset V} (hv : v ∈ W) :
    P G W = P G (nb G v W) + P G (nn G v W) + 2 * cr G (nb G v W) (nn G v W)
      + 2 * dg G v W := by sorry
