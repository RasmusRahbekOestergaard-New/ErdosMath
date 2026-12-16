import Mathlib
import Definitions.Def_EH_LargeConductor

open Finset
open scoped Classical
open ElliottHalberstam

theorem ElliottHalberstam.elliottHalberstamConjecture_iff_largeConductorTail {σ : ℝ} (hσ : σ < 1 / 2) :
    ElliottHalberstamConjecture ↔
      ∀ θ : ℝ, 1 / 2 < θ → θ < 1 → ∀ A : ℝ, 0 < A →
        ∃ B : ℝ, 0 < B ∧ LargeConductorTail σ θ A B := by sorry
