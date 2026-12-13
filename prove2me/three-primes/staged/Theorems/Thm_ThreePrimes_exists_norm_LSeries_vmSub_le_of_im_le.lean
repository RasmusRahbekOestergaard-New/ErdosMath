import Mathlib
import Definitions.Def_TP_ThreePrimes_ZetaPole

open Complex Filter Topology LSeries
open scoped ArithmeticFunction.vonMangoldt
open ThreePrimes

theorem ThreePrimes.exists_norm_LSeries_vmSub_le_of_im_le (k : ℕ) (T : ℝ) :
    ∃ C : ℝ, ∀ s : ℂ, 1 < s.re → s.re ≤ 2 → |s.im| ≤ T →
      ‖LSeries (fun n ↦ ((Λ n : ℂ) - 1) * ((Real.log n : ℝ) : ℂ) ^ k) s‖ ≤ C := by sorry
