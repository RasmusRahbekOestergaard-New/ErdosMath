import Mathlib
import Definitions.Def_E617_Pairs

open Finset
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
open Erdos617
variable {V : Type*} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

theorem Erdos617.terminal {C : Finset V} (hA : Adm G C) (hα : AlphaLe G C 2) (hK : ¬ HasK6 G C)
    {w : V} (hw : w ∈ C) (h5 : (nn G w C).card = 5) (h7 : 7 ≤ dg G w C) : False := by sorry
