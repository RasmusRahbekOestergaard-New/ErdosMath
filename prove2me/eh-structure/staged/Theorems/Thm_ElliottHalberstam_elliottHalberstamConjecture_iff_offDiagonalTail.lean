import Mathlib
import Definitions.Def_EH_CharacterOffDiagonal

open Finset
open scoped Classical
open ElliottHalberstam

theorem ElliottHalberstam.elliottHalberstamConjecture_iff_offDiagonalTail {σ : ℝ} (hσ : σ < 1 / 2) :
    ElliottHalberstamConjecture ↔
      ∀ θ : ℝ, 1 / 2 < θ → θ < 1 → ∀ A : ℝ, 0 < A → OffDiagonalTail σ θ A := by sorry
