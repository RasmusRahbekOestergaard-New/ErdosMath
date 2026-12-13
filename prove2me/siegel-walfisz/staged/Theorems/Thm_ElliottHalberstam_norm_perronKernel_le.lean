import Mathlib
import Definitions.Def_EH_PerronKernel

open MeasureTheory Complex Real Set Filter FourierTransform
open ElliottHalberstam

theorem ElliottHalberstam.norm_perronKernel_le {c : ℝ} (hc : 1 ≤ c) (ξ : ℝ) :
    ‖perronKernel c ξ‖ ≤ 4 * (1 + ‖ξ‖) ^ (-(2 : ℝ)) := by sorry
