import Mathlib
import Definitions.Def_EH_CharacterOffDiagonal

open Finset
open scoped Classical
open ElliottHalberstam

theorem ElliottHalberstam.offDiagonal_sandwich (x : ℝ) (D : ℕ) {q : ℕ} [NeZero q] :
    EOff x D q ≤ ELarge x D q ∧ ELarge x D q ≤ EOff x D q + diagonalRoot x D q := by sorry
