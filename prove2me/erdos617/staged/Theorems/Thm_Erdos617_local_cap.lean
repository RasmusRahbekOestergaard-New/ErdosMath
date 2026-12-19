import Mathlib
import Definitions.Def_E617_Tools

open Finset
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
open Erdos617
variable {V : Type*} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

theorem Erdos617.local_cap {v : V} {W : Finset V} (hA : Adm G W) (hv : v ∈ W) (hd : dg G v W = 6) :
    P G (nb G v W) ≤ 20 := by sorry
