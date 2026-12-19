import Mathlib
import Definitions.Def_E617_Tools

open Finset
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
open Erdos617
variable {V : Type*} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

theorem Erdos617.nn_clq {x : V} {U : Finset V} (hx : x ∈ U) (hα : AlphaLe G U 2) : Clq G (nn G x U) := by sorry
