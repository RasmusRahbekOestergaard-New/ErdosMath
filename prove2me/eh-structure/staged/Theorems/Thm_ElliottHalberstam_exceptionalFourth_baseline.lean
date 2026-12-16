import Mathlib
import Definitions.Def_EH_Level05005

open Finset
open scoped Classical
open ElliottHalberstam

theorem ElliottHalberstam.exceptionalFourth_baseline {σ θ : ℝ} (hθ : θ ≤ 1) (A : ℝ) {x : ℕ} (hx : 2 < x) :
    exceptionalFourth σ θ A x ≤ 55296 * (Real.log x ^ 5 * (x : ℝ) ^ (4 - 3 * σ)) := by sorry
