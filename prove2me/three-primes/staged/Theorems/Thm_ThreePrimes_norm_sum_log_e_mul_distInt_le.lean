import Mathlib
import Definitions.Def_EH_UnsmoothedSums
import Definitions.Def_EH_SiegelWalfiszReduction
import Definitions.Def_TP_ThreePrimes_CircleMethod

open Finset Complex ArithmeticFunction ElliottHalberstam
open ThreePrimes

theorem ThreePrimes.norm_sum_log_e_mul_distInt_le (X : ℕ) (β : ℝ) :
    ‖∑ n ∈ Ioc 0 X, (Real.log n : ℂ) * e (n * β)‖ * (2 * distInt β) ≤ 2 * Real.log (X + 1) := by sorry
