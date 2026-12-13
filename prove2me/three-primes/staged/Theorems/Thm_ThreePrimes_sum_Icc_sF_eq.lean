import Mathlib
import Definitions.Def_TP_ThreePrimes_SingularSeries

open Finset ArithmeticFunction
open scoped ArithmeticFunction.Moebius
open ThreePrimes

theorem ThreePrimes.sum_Icc_sF_eq (N P : ℕ) :
    ∑ q ∈ Icc 1 P, sF N q =
      ∑ t ∈ (primesLE P).powerset.filter (fun t ↦ ∏ p ∈ t, p ≤ P), sF N (∏ p ∈ t, p) := by sorry
