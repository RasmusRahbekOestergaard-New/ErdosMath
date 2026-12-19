import Mathlib
import Definitions.Def_E617_Main
import Theorems.Thm_Erdos617_erdos617_six_of_brooks
import Theorems.Thm_Erdos617_brooksSix

open Finset
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
open Erdos617
theorem solution (χ : Sym2 (Fin 37) → Fin 6) :
    ∃ S : Finset (Fin 37), S.card = 7 ∧ ∃ c : Fin 6, ∀ x ∈ S, ∀ y ∈ S, x ≠ y → χ s(x, y) ≠ c :=
  erdos617_six_of_brooks brooksSix χ
