import Mathlib
import Definitions.Def_TP_ThreePrimes_SingularSeries

open Finset ArithmeticFunction
open scoped ArithmeticFunction.Moebius
open ThreePrimes

theorem ThreePrimes.sq_sF_prod_mul_le (N : ℕ) (t : Finset ℕ) (ht : ∀ p ∈ t, p.Prime) :
    sF N (∏ p ∈ t, p) ^ 2 * ((∏ p ∈ t, p : ℕ) : ℝ) ^ 3 ≤ 16 := by sorry
