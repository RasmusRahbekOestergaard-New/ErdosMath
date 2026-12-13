import Mathlib
import Definitions.Def_EH_PerronKernel
import Theorems.Thm_ElliottHalberstam_half_le_norm_add_mul_I

open MeasureTheory Complex Real Set Filter FourierTransform
open ElliottHalberstam
open ElliottHalberstam in
theorem solution {c : ℝ} (hc : 1 ≤ c) (ξ : ℝ) :
    ‖perronKernel c ξ‖ ≤ 4 * (1 + ‖ξ‖) ^ (-(2 : ℝ)) := by
  have h1 := half_le_norm_add_mul_I hc ξ
  have h2 := half_le_norm_add_mul_I (show (1 : ℝ) ≤ c + 1 by linarith) ξ
  push_cast at h2
  have hpos : 0 < (1 + |ξ|) / 2 := by positivity
  rw [perronKernel, norm_div, norm_one, norm_mul, Real.norm_eq_abs]
  calc 1 / (‖(c : ℂ) + 2 * π * ξ * I‖ * ‖(c : ℂ) + 1 + 2 * π * ξ * I‖)
      ≤ 1 / ((1 + |ξ|) / 2 * ((1 + |ξ|) / 2)) :=
        one_div_le_one_div_of_le (by positivity) (mul_le_mul h1 h2 hpos.le (norm_nonneg _))
    _ = 4 * (1 + |ξ|) ^ (-(2 : ℝ)) := by
        rw [Real.rpow_neg (by positivity), Real.rpow_two]; field_simp; ring
