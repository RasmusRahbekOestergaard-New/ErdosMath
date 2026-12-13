import Mathlib
import Definitions.Def_EH_Vaughan

section
open ArithmeticFunction
open scoped ArithmeticFunction.Moebius ArithmeticFunction.zeta

namespace ElliottHalberstam

theorem low_add_high (f : ArithmeticFunction ℝ) (U : ℕ) : low f U + high f U = f := by
  ext n
  by_cases h : n ≤ U <;> simp [h]

end ElliottHalberstam
end

open ArithmeticFunction
open scoped ArithmeticFunction.Moebius ArithmeticFunction.zeta
open ElliottHalberstam
open ElliottHalberstam in
theorem solution (U V : ℕ) :
    (Λ : ArithmeticFunction ℝ) =
      low Λ V + low (μ : ArithmeticFunction ℝ) U * log
        - low (μ : ArithmeticFunction ℝ) U * low Λ V * (ζ : ArithmeticFunction ℝ)
        + high (μ : ArithmeticFunction ℝ) U * high Λ V * (ζ : ArithmeticFunction ℝ) := by
  have h1 := (low_add_high Λ V).symm
  have h2 := (low_add_high (μ : ArithmeticFunction ℝ) U).symm
  have h3 : (Λ : ArithmeticFunction ℝ) * (ζ : ArithmeticFunction ℝ) = log := vonMangoldt_mul_zeta
  have h4 : (μ : ArithmeticFunction ℝ) * (ζ : ArithmeticFunction ℝ) = 1 :=
    coe_moebius_mul_coe_zeta
  linear_combination h1 + low (μ : ArithmeticFunction ℝ) U * h3
    - low (μ : ArithmeticFunction ℝ) U * (ζ : ArithmeticFunction ℝ) * h1
    + high Λ V * (ζ : ArithmeticFunction ℝ) * h2 - high Λ V * h4
