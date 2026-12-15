import Mathlib
import Definitions.Def_EH_ExceptionalModuli

open Finset
open scoped Classical
open ElliottHalberstam

theorem ElliottHalberstam.primeWindow_of_exceptional {σ θ : ℝ} (hθ : θ ≤ 1)
    (h : ∀ A : ℝ, 0 < A → ∃ C > (0 : ℝ), ∀ x : ℕ, 2 < x →
      ∑ q ∈ exceptionalModuli σ θ A x, E x q ≤ C * x / Real.log x ^ A) :
    PrimeWindowBound σ θ := by sorry
