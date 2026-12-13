import Mathlib
import Definitions.Def_EH_PerronKernel

open MeasureTheory Complex Real Set Filter FourierTransform
open ElliottHalberstam

theorem ElliottHalberstam.fourier_perronFun {c : ℝ} (hc : 0 < c) (ξ : ℝ) :
    𝓕 (perronFun c) ξ = perronKernel c ξ := by sorry
