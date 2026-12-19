import Mathlib
import Definitions.Def_E617_Pairs

open Finset
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
open Erdos617
variable {V : Type*} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

theorem Erdos617.P3 {W : Finset V} (hA : Adm G W) (hc : W.card = 18) (hα : AlphaLe G W 3)
    (hP : P G W ≤ 110) : HasK6 G W := by sorry
