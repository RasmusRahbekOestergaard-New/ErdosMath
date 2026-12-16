import Mathlib
import Definitions.Def_EH_Level05005

open Finset
open scoped Classical
open ElliottHalberstam

theorem ElliottHalberstam.primeWindow_E_le {σ θ : ℝ} (hθ : θ ≤ 1) {x : ℕ} (hx : 2 < x)
    {q : ℕ} (hq : q ∈ primeWindow σ θ x) :
    E x q ≤ 12 * Real.log x * (x : ℝ) ^ (1 - σ) := by sorry
