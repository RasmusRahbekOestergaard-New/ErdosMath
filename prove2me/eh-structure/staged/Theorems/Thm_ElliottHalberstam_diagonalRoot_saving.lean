import Mathlib
import Definitions.Def_EH_CharacterDiagonal

open Finset ArithmeticFunction
open scoped Classical
open ElliottHalberstam

theorem ElliottHalberstam.diagonalRoot_saving {θ A : ℝ} (hθ : θ < 1) (hA : 0 < A) :
    ∃ C > (0 : ℝ), ∀ x : ℝ, 2 < x →
      ∑ q ∈ Icc 1 ⌊x ^ θ⌋₊, diagonalRoot x ⌊Real.log x ^ (A + A + 7)⌋₊ q ≤
        C * x / Real.log x ^ A := by sorry
