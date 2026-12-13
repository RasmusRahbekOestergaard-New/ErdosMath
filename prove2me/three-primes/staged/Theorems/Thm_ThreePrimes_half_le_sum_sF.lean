import Mathlib
import Definitions.Def_TP_ThreePrimes_SingularSeries

open Finset ArithmeticFunction
open scoped ArithmeticFunction.Moebius
open ThreePrimes

theorem ThreePrimes.half_le_sum_sF {N : ℕ} (hN : Odd N) {P : ℕ} (hP : 256 ≤ P) :
    1 / 2 ≤ ∑ q ∈ Icc 1 P, sF N q := by sorry
