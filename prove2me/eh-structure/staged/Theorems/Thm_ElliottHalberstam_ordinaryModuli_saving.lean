import Mathlib
import Definitions.Def_EH_ExceptionalModuli

open Finset
open scoped Classical
open ElliottHalberstam

theorem ElliottHalberstam.ordinaryModuli_saving {σ θ A : ℝ} (hθ : θ ≤ 1) {x : ℕ} (hx : 2 < x) :
    ∑ q ∈ primeWindow σ θ x \ exceptionalModuli σ θ A x, E x q ≤
      8 * x / Real.log x ^ A := by sorry
