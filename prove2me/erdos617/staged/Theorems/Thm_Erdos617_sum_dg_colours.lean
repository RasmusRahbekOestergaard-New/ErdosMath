import Mathlib
import Definitions.Def_E617_Main

open Finset
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
open Erdos617
variable {n k : ℕ} (χ : Sym2 (Fin n) → Fin k)

theorem Erdos617.sum_dg_colours (x : Fin n) (W : Finset (Fin n)) :
    ∑ c : Fin k, dg (colourGraph χ c) x W = (W.erase x).card := by sorry
