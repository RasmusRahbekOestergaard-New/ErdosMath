import Mathlib

open MeasureTheory Complex Real Set Filter FourierTransform

theorem ElliottHalberstam.half_le_norm_add_mul_I {c : ℝ} (hc : 1 ≤ c) (ξ : ℝ) :
    (1 + |ξ|) / 2 ≤ ‖(c : ℂ) + 2 * π * ξ * I‖ := by sorry
