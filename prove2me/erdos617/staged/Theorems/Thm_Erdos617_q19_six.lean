import Mathlib
import Definitions.Def_E617_Pairs

open Finset
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
open Erdos617
variable {V : Type*} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

theorem Erdos617.q19_six {W : Finset V} {v : V} (hv : v ∈ W) (hd : dg G v W = 6)
    (hUc : (nn G v W).card = 12) (hmin : ∀ x ∈ W, 6 ≤ dg G x W) (hα : AlphaLe G W 3)
    (hK : ¬ HasK6 G W) (hcap : P G (nb G v W) ≤ 20)
    (hbud : P G (nb G v W) + 2 * cr G (nb G v W) (nn G v W) ≤ 48) : False := by sorry
