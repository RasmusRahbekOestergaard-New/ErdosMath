import Mathlib
import Definitions.Def_EH_ThetaForm

open Finset ArithmeticFunction
open ElliottHalberstam

theorem ElliottHalberstam.absorb (k : ℕ) {β A : ℝ} (hβ : β < 1) (hA : 0 < A) :
    ∃ C > (0 : ℝ), ∀ x : ℝ, 2 < x →
      Real.log x ^ k * x ^ β ≤ C * (x / Real.log x ^ A) := by sorry
