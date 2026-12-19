import Mathlib
import Definitions.Def_E617_Pairs

open Finset
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
open Erdos617
variable {V : Type*} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

theorem Erdos617.no_k6_thirteen {C : Finset V} (hA : Adm G C) (hc : C.card = 13) (hα : AlphaLe G C 2) :
    ¬ HasK6 G C := by sorry
