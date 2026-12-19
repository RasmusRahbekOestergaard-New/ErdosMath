import Mathlib
import Definitions.Def_E617_Pairs

open Finset
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
open Erdos617
variable {V : Type*} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

theorem Erdos617.P4 {W : Finset V} (hA : Adm G W) (hc : W.card = 24) (hα : AlphaLe G W 4)
    (hP : P G W ≤ 140) : HasK6 G W := by sorry
