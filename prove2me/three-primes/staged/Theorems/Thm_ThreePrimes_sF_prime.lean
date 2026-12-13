import Mathlib
import Definitions.Def_TP_ThreePrimes_SingularSeries

open Finset ArithmeticFunction
open scoped ArithmeticFunction.Moebius
open ThreePrimes

theorem ThreePrimes.sF_prime {p : ℕ} (hp : p.Prime) (N : ℕ) :
    sF N p = (1 - if p ∣ N then (p : ℝ) else 0) / ((p : ℝ) - 1) ^ 3 := by sorry
