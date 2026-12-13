import Mathlib
import Definitions.Def_TP_ThreePrimes_SingularSeries

open Finset ArithmeticFunction
open scoped ArithmeticFunction.Moebius
open ThreePrimes

theorem ThreePrimes.abs_tail_le (N P : ℕ) (hP : 1 ≤ P) :
    |∑ t ∈ (primesLE P).powerset.filter (fun t ↦ ¬ ∏ p ∈ t, p ≤ P), sF N (∏ p ∈ t, p)| ≤
      8 / Real.sqrt P := by sorry
