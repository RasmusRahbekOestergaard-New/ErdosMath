import Mathlib
import Definitions.Def_TP_ThreePrimes_SingularSeries

open Finset ArithmeticFunction
open scoped ArithmeticFunction.Moebius
open ThreePrimes

theorem ThreePrimes.abs_sF_le (N q : ℕ) : |sF N q| ≤ 1 / (q.totient : ℝ) ^ 2 := by sorry
