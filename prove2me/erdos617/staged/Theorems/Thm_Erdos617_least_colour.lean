import Mathlib
import Definitions.Def_E617_Main

open Finset
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
open Erdos617

theorem Erdos617.least_colour (hB : BrooksSix) (G : SimpleGraph (Fin 37)) [DecidableRel G.Adj]
    (hA : Adm G univ) (hαG : AlphaLe G univ 6) (hc : P G univ ≤ 222) : False := by sorry
