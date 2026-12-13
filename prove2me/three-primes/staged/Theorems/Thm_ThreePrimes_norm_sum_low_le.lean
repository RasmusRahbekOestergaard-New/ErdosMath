import Mathlib
import Definitions.Def_TP_ThreePrimes_Vinogradov

open Finset Complex ArithmeticFunction ElliottHalberstam
open scoped ArithmeticFunction.Moebius ArithmeticFunction.zeta
open ThreePrimes

theorem ThreePrimes.norm_sum_low_le (N V : ℕ) (α : ℝ) :
    ‖∑ n ∈ Ioc 0 N, (low Λ V n : ℂ) * e (n * α)‖ ≤ V * Real.log N := by sorry
