import Mathlib
import Definitions.Def_EH_PerronKernel

open MeasureTheory Complex Real Set Filter FourierTransform
open ElliottHalberstam

theorem ElliottHalberstam.half_le_norm_add_mul_I {c : ℝ} (hc : 1 ≤ c) (ξ : ℝ) :
    (1 + |ξ|) / 2 ≤ ‖(c : ℂ) + 2 * π * ξ * I‖ := by sorry
