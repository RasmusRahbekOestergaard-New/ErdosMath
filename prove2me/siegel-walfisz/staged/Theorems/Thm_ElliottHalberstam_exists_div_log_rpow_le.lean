import Mathlib
import Definitions.Def_EH_PartialSummation

open Finset Real ArithmeticFunction
open ElliottHalberstam

theorem ElliottHalberstam.exists_div_log_rpow_le {A : ℝ} (hA : 0 < A) :
    ∃ K > (0 : ℝ), ∀ y x : ℝ, 2 ≤ y → y ≤ x →
      y / Real.log y ^ A ≤ K * x / Real.log x ^ A := by sorry
