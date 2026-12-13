import Mathlib
import Definitions.Def_TP_ThreePrimes_SingularSeries

open Finset ArithmeticFunction
open scoped ArithmeticFunction.Moebius
open ThreePrimes

theorem ThreePrimes.prod_one_sub_inv_sq (K : ℕ) (hK : 1 ≤ K) :
    ∏ m ∈ Icc 2 K, (1 - 1 / (m : ℝ) ^ 2) = ((K : ℝ) + 1) / (2 * K) := by sorry
