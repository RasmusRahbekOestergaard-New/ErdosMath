import Mathlib
import Definitions.Def_BDH_BarbanDavenportHalberstam

open Finset ArithmeticFunction
open ElliottHalberstam
open scoped Classical

theorem ElliottHalberstam.sum_Ico_inv_mul_succ {Q₁ : ℕ} (hQ₁ : 1 ≤ Q₁) {R : ℕ} (hR : Q₁ ≤ R) :
    ∑ d ∈ Ico Q₁ R, (1 : ℝ) / ((d : ℝ) * (d + 1)) = 1 / Q₁ - 1 / R := by sorry
