import Mathlib
import Definitions.Def_TP_ThreePrimes_Reduction

open Finset ArithmeticFunction Filter Asymptotics
open ThreePrimes

theorem ThreePrimes.sum_triple_first_le (N : ℕ) (P : ℕ → Prop) [DecidablePred P] :
    ∑ a ∈ Icc 1 N, ∑ b ∈ Icc 1 N, ∑ c ∈ Icc 1 N,
      (if a + b + c = N ∧ P a then (1 : ℝ) else 0) ≤ ((Icc 1 N).filter P).card * N := by sorry
