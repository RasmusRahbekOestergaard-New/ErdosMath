import Mathlib
import Definitions.Def_TP_ThreePrimes_Assembly

open Finset ArithmeticFunction ElliottHalberstam
open scoped ArithmeticFunction.Moebius Classical
open ThreePrimes
theorem solution (N P : ℕ) :
    ∑ x ∈ arcIdx P, cq x.1 ^ 3 * e (-(N * ((x.2 : ℝ) / x.1))) =
      ∑ q ∈ Icc 1 P, cq q ^ 3 * ram q (-(N : ℤ)) := by
  rw [arcIdx, sum_sigma]
  refine sum_congr rfl fun q _ ↦ ?_
  rw [ram, mul_sum]
  refine sum_congr rfl fun a _ ↦ ?_
  congr 2
  push_cast
  ring
