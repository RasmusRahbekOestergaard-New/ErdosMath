import Mathlib
import Definitions.Def_TP_ThreePrimes_ZetaDBound

open Finset
open scoped ArithmeticFunction.vonMangoldt
open ThreePrimes
open ElliottHalberstam

theorem ThreePrimes.exists_norm_LSeries_vmSubLog_le (k : ℕ) :
    ∃ M > (0 : ℝ), ∀ s : ℂ, 1 < s.re → s.re ≤ 2 →
      ‖LSeries (vmSubLog k) s‖
        ≤ M * ((1 + Real.log ((k + 1 : ℕ) + ‖s‖)) ^ 3 * (s.re - 1) ^ (-(3 / 4 : ℝ))) ^ (k + 1) := by sorry
