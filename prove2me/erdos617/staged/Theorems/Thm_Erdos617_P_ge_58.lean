import Mathlib
import Definitions.Def_E617_Pairs

open Finset
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
open Erdos617
variable {V : Type*} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

theorem Erdos617.P_ge_58 {U : Finset V} (hU : U.card = 11) (hα : AlphaLe G U 2) (hK : ¬ HasK6 G U) :
    58 ≤ P G U := by sorry
