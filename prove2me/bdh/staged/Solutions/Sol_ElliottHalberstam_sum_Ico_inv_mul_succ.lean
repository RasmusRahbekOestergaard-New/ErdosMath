import Mathlib
import Definitions.Def_BDH_BarbanDavenportHalberstam

open Finset ArithmeticFunction
open ElliottHalberstam
open scoped Classical
theorem solution {Q₁ : ℕ} (hQ₁ : 1 ≤ Q₁) {R : ℕ} (hR : Q₁ ≤ R) :
    ∑ d ∈ Ico Q₁ R, (1 : ℝ) / ((d : ℝ) * (d + 1)) = 1 / Q₁ - 1 / R := by
  induction R, hR using Nat.le_induction with
  | base => simp
  | succ n hn ih =>
    rw [sum_Ico_succ_top hn, ih]
    have : (1 : ℝ) ≤ n := by exact_mod_cast hQ₁.trans hn
    push_cast
    field_simp
    ring
