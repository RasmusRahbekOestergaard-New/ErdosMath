import Mathlib
import Definitions.Def_EH_Level05005

open Finset
open scoped Classical
open ElliottHalberstam

theorem ElliottHalberstam.many_exceptional_of_not_ehLevel {σ θ : ℝ} (hσ : σ < 1 / 2) (hθ : θ ≤ 1)
    (hf : ¬ EHLevel θ) :
    ∃ A : ℝ, 0 < A ∧ ∀ N : ℕ, ∀ K > (0 : ℝ), ∃ x : ℕ, N < x ∧ 2 < x ∧
      K * (x : ℝ) ^ σ / Real.log x ^ (A + 1) < ((exceptionalModuli σ θ A x).card : ℝ) := by sorry
