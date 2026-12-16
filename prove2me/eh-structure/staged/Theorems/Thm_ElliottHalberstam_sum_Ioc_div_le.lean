import Mathlib
import Definitions.Def_BDH_BarbanDavenportHalberstam

open Finset ArithmeticFunction
open ElliottHalberstam
open scoped Classical

theorem ElliottHalberstam.sum_Ioc_div_le (a : ℕ → ℝ) (ha : ∀ d, 0 ≤ a d) {α β : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β)
    (hL : ∀ r : ℕ, ∑ d ∈ Icc 1 r, a d ≤ α + β * (r : ℝ) ^ 2) {Q₁ : ℕ} (hQ₁ : 1 ≤ Q₁) (R : ℕ) :
    ∑ d ∈ Ioc Q₁ R, a d / d ≤ 2 * α / Q₁ + 2 * β * R := by sorry
