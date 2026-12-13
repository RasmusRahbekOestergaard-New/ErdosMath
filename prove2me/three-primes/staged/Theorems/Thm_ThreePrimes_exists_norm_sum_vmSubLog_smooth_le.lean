import Mathlib
import Definitions.Def_EH_UnsmoothedSums
import Definitions.Def_TP_ThreePrimes_ZetaDBound

open Finset MeasureTheory
open scoped ArithmeticFunction.vonMangoldt
open ThreePrimes
open ElliottHalberstam

theorem ThreePrimes.exists_norm_sum_vmSubLog_smooth_le (k : ℕ) :
    ∃ C > (0 : ℝ), ∃ y₀ : ℝ, ∀ y : ℝ, y₀ ≤ y →
      ‖∑ n ∈ Ioc 0 ⌊y⌋₊, vmSubLog k n * ((1 - n / y : ℝ) : ℂ)‖
        ≤ C * y * (Real.log y ^ (7 / 8 : ℝ)) ^ (k + 1) := by sorry
