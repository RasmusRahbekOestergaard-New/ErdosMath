import Mathlib
import Definitions.Def_TP_ThreePrimes_Assembly

open Finset ArithmeticFunction ElliottHalberstam
open scoped ArithmeticFunction.Moebius Classical
open ThreePrimes

theorem ThreePrimes.sum_arcIdx_main (N P : ℕ) :
    ∑ x ∈ arcIdx P, cq x.1 ^ 3 * e (-(N * ((x.2 : ℝ) / x.1))) =
      ∑ q ∈ Icc 1 P, cq q ^ 3 * ram q (-(N : ℤ)) := by sorry
