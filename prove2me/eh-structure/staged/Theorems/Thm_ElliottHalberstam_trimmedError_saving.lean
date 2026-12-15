import Mathlib
import Definitions.Def_EH_ResidueMeanSquare

open Finset
open scoped Classical
open ElliottHalberstam

theorem ElliottHalberstam.trimmedError_saving {θ A B : ℝ} (hθ : θ < 1) (hA : 0 < A) (hB : 0 ≤ B) :
    ∃ C > (0 : ℝ), ∀ x : ℝ, 2 < x →
      ∑ q ∈ Icc 1 ⌊x ^ θ⌋₊, trimmedError x B q ≤ C * x / Real.log x ^ A := by sorry
