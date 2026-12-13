import Mathlib
import Definitions.Def_TP_ThreePrimes_PNT

open Finset
open scoped ArithmeticFunction.vonMangoldt
open ThreePrimes
open ElliottHalberstam

theorem ThreePrimes.exists_norm_sum_vmSub_le {A : ℝ} (hA : 0 < A) :
    ∃ C > (0 : ℝ), ∀ x : ℝ, Real.exp 1 ≤ x →
      ‖∑ n ∈ Ioc 0 ⌊x⌋₊, ((Λ n : ℂ) - 1)‖ ≤ C * x / Real.log x ^ A := by sorry
