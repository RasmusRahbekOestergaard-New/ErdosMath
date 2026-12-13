import Mathlib
import Definitions.Def_TP_ThreePrimes_ZetaDBound

open Finset
open scoped ArithmeticFunction.vonMangoldt
open ThreePrimes
open ElliottHalberstam

theorem ThreePrimes.exists_norm_LSeries_vmLog_one_le (k : ℕ) :
    ∃ M > (0 : ℝ), ∀ s : ℂ, 1 < s.re → s.re ≤ 2 → 1 ≤ |s.im| →
      ‖LSeries (fun n : ℕ ↦ (Λ n : ℂ) * ((Real.log n : ℝ) : ℂ) ^ k) s‖
        ≤ M * ((1 + Real.log ‖s‖) ^ 3 * (s.re - 1) ^ (-(3 / 4 : ℝ))) ^ (k + 1) := by sorry
