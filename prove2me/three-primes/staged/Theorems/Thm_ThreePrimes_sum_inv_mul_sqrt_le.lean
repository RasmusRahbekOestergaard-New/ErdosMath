import Mathlib
import Definitions.Def_TP_ThreePrimes_SingularSeries

open Finset ArithmeticFunction
open scoped ArithmeticFunction.Moebius
open ThreePrimes

theorem ThreePrimes.sum_inv_mul_sqrt_le (P : ℕ) (hP : 1 ≤ P) (K : ℕ) :
    ∑ q ∈ Ioc P K, 1 / ((q : ℝ) * Real.sqrt q) ≤ 2 / Real.sqrt P := by sorry
