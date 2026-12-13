import Mathlib
import Definitions.Def_EH_UnsmoothedSums
import Definitions.Def_EH_SiegelWalfiszReduction
import Definitions.Def_TP_ThreePrimes_CircleMethod
import Theorems.Thm_ElliottHalberstam_norm_dirichlet_mul_le
import Theorems.Thm_ThreePrimes_norm_sum_log_e_le_aux

section
open Finset

namespace ElliottHalberstam

theorem distInt_nonneg (x : ℝ) : 0 ≤ distInt x := abs_nonneg _

variable {ι : Type*}

variable [DecidableEq ι]

end ElliottHalberstam
end

open Finset Complex ArithmeticFunction ElliottHalberstam
open ThreePrimes
theorem solution (X : ℕ) (β : ℝ) :
    ‖∑ n ∈ Ioc 0 X, (Real.log n : ℂ) * e (n * β)‖ * (2 * distInt β) ≤ 2 * Real.log (X + 1) := by
  have hlog : 0 ≤ Real.log (X + 1) := Real.log_nonneg (by
    have : (0 : ℝ) ≤ X := by positivity
    linarith)
  rcases (distInt_nonneg β).eq_or_lt with h | h
  · rw [← h]; simp; positivity
  · have := norm_sum_log_e_le_aux X β (B := 1 / (2 * distInt β)) (fun m _ ↦ by
      rw [le_div_iff₀ (by positivity)]
      exact norm_dirichlet_mul_le m β)
    calc _ ≤ 1 / (2 * distInt β) * (2 * Real.log (X + 1)) * (2 * distInt β) :=
          mul_le_mul_of_nonneg_right this (by positivity)
      _ = 2 * Real.log (X + 1) := by field_simp
