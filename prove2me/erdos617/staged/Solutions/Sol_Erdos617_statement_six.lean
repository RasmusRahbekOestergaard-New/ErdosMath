import Mathlib
import Definitions.Def_E617_Main
import Theorems.Thm_Erdos617_erdos617_six_of_brooks
import Theorems.Thm_Erdos617_brooksSix

section
open Finset

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace Erdos617

section colouring

variable {n k : ℕ} (χ : Sym2 (Fin n) → Fin k)

end colouring

/-- Erdős Problem 617 holds for `r = 6`, given the case of Brooks's theorem stated above. -/
theorem statement_six_of_brooks (hB : BrooksSix) : Statement 6 := erdos617_six_of_brooks hB

end Erdos617
end

open Finset
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
open Erdos617
theorem solution : Statement 6 := statement_six_of_brooks brooksSix
