import Mathlib
import Definitions.Def_EH_Level05005

open Finset
open scoped Classical
open ElliottHalberstam

theorem ElliottHalberstam.exceptionalWeight_mul_le_card {σ θ : ℝ} (hθ : θ ≤ 1) (A : ℝ) {x : ℕ} (hx : 2 < x) :
    exceptionalWeight σ θ A x * (x : ℝ) ^ σ ≤
      ((exceptionalModuli σ θ A x).card : ℝ) * (3 * Real.log x) := by sorry
