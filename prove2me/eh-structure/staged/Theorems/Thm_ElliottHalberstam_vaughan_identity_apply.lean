import Mathlib
import Definitions.Def_EH_Vaughan

open ArithmeticFunction
open scoped ArithmeticFunction.Moebius ArithmeticFunction.zeta
open ElliottHalberstam

theorem ElliottHalberstam.vaughan_identity_apply (U V : ℕ) {n : ℕ} (hn : V < n) :
    Λ n = (low (μ : ArithmeticFunction ℝ) U * log) n
        - (low (μ : ArithmeticFunction ℝ) U * low Λ V * (ζ : ArithmeticFunction ℝ)) n
        + (high (μ : ArithmeticFunction ℝ) U * high Λ V * (ζ : ArithmeticFunction ℝ)) n := by sorry
