import Mathlib
import Definitions.Def_EH_BasicMore
import Definitions.Def_EH_Basic

open Finset Real ArithmeticFunction
open ElliottHalberstam

theorem ElliottHalberstam.elliottHalberstamConjecture_iff :
    ElliottHalberstamConjecture ↔
      ∀ θ : ℝ, θ < 1 → ∀ A : ℝ, 0 < A → ∃ C > (0 : ℝ), ∀ x : ℕ, 2 < x →
        ∑ q ∈ Icc 1 ⌊(x : ℝ) ^ θ⌋₊, E x q ≤ C * x / Real.log x ^ A := by sorry
