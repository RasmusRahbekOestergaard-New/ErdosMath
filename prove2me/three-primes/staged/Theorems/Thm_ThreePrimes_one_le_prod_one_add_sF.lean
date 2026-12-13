import Mathlib
import Definitions.Def_TP_ThreePrimes_SingularSeries

open Finset ArithmeticFunction
open scoped ArithmeticFunction.Moebius
open ThreePrimes

theorem ThreePrimes.one_le_prod_one_add_sF {N : ℕ} (hN : Odd N) {P : ℕ} (hP : 2 ≤ P) :
    1 ≤ ∏ p ∈ primesLE P, (1 + sF N p) := by sorry
