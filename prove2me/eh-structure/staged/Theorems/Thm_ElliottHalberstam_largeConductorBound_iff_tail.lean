import Mathlib
import Definitions.Def_EH_LargeConductor

open Finset
open scoped Classical
open ElliottHalberstam

theorem ElliottHalberstam.largeConductorBound_iff_tail {σ θ A B : ℝ} (hσ : σ < 1 / 2)
    (hA : 0 < A) (hB : 0 ≤ B) :
    LargeConductorBound θ A B ↔ LargeConductorTail σ θ A B := by sorry
