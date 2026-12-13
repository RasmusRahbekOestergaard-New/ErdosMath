import Mathlib
import Definitions.Def_EH_PerronKernel

open MeasureTheory Complex Real Set Filter FourierTransform
open ElliottHalberstam

theorem ElliottHalberstam.integral_cpow_mul_perronKernel {c : ℝ} (hc : 1 ≤ c) {w : ℝ} (hw : 0 < w) :
    ∫ ξ : ℝ, (w : ℂ) ^ ((c : ℂ) + 2 * π * ξ * I) * perronKernel c ξ
      = if 1 ≤ w then ((1 - 1 / w : ℝ) : ℂ) else 0 := by sorry
