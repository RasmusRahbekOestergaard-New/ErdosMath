import Mathlib
import Definitions.Def_EH_UnsmoothedSums
import Definitions.Def_TP_ThreePrimes_ZetaDBound

open Finset MeasureTheory
open scoped ArithmeticFunction.vonMangoldt
open ThreePrimes
open ElliottHalberstam

theorem ThreePrimes.exists_norm_sum_vmSubLog_le (k : ℕ) :
    ∃ C > (0 : ℝ), ∃ y₁ : ℝ, ∀ y : ℝ, y₁ ≤ y →
      ‖∑ n ∈ Ioc 0 ⌊y⌋₊, vmSubLog k n‖ ≤ C * y * (Real.log y ^ (15 / 16 : ℝ)) ^ (k + 1) := by sorry
