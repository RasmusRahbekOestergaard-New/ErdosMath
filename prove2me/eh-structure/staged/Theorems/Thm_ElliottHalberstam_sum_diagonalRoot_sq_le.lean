import Mathlib
import Definitions.Def_EH_CharacterDiagonal

open Finset ArithmeticFunction
open scoped Classical
open ElliottHalberstam

theorem ElliottHalberstam.sum_diagonalRoot_sq_le {x : ℝ} (hx : 2 < x) (D Q : ℕ) (hQ : (Q : ℝ) ≤ x) :
    (∑ q ∈ Icc 1 Q, diagonalRoot x D q) ^ 2 ≤
      192 * x * (Real.log x ^ 7 * (8 * x / (max 1 D : ℕ) + 20 * Q)) := by sorry
