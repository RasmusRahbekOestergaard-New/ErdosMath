import Mathlib
import Definitions.Def_EH_PerronKernel

open MeasureTheory Complex Real Set Filter FourierTransform
open ElliottHalberstam

theorem ElliottHalberstam.norm_sum_smooth_le_of_LSeries_bound {b : ℕ → ℂ} {c y : ℝ} (hc : 1 ≤ c) (hy : 0 < y)
    (hb : LSeriesSummable b c) {G : ℝ → ℝ} (hG : Integrable G)
    (hbound : ∀ ξ : ℝ, ‖LSeries b ((c : ℂ) + 2 * π * ξ * I)‖ * ‖perronKernel c ξ‖ ≤ G ξ) :
    ‖∑ n ∈ Finset.Ioc 0 ⌊y⌋₊, b n * ((1 - n / y : ℝ) : ℂ)‖ ≤ y ^ c * ∫ ξ, G ξ := by sorry
