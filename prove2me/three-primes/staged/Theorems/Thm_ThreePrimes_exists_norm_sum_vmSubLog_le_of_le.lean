import Mathlib
import Definitions.Def_TP_ThreePrimes_PNT

open Finset
open scoped ArithmeticFunction.vonMangoldt
open ThreePrimes
open ElliottHalberstam

theorem ThreePrimes.exists_norm_sum_vmSubLog_le_of_le (k : ℕ) :
    ∃ C > (0 : ℝ), ∀ y : ℝ, Real.exp 1 ≤ y → ∀ m : ℕ, (m : ℝ) ≤ y →
      ‖∑ n ∈ Ioc 0 m, vmSubLog k n‖ ≤ C * y * (Real.log y ^ (15 / 16 : ℝ)) ^ (k + 1) := by sorry
