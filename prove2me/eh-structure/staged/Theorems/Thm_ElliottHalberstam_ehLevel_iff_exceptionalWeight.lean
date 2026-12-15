import Mathlib
import Definitions.Def_EH_ExceptionalModuli

open Finset
open scoped Classical
open ElliottHalberstam

theorem ElliottHalberstam.ehLevel_iff_exceptionalWeight {σ θ : ℝ} (hσ : σ < 1 / 2) (hθ : θ ≤ 1) :
    EHLevel θ ↔ ExceptionalWeightBound σ θ := by sorry
