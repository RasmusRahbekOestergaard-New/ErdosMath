import Mathlib
import Definitions.Def_EH_Vaughan

open ArithmeticFunction
open scoped ArithmeticFunction.Moebius ArithmeticFunction.zeta
open ElliottHalberstam

theorem ElliottHalberstam.vaughan_identity (U V : ℕ) :
    (Λ : ArithmeticFunction ℝ) =
      low Λ V + low (μ : ArithmeticFunction ℝ) U * log
        - low (μ : ArithmeticFunction ℝ) U * low Λ V * (ζ : ArithmeticFunction ℝ)
        + high (μ : ArithmeticFunction ℝ) U * high Λ V * (ζ : ArithmeticFunction ℝ) := by sorry
