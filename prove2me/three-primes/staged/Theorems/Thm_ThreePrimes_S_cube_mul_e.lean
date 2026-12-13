import Mathlib
import Definitions.Def_TP_ThreePrimes_CircleMethod

open Finset Complex ArithmeticFunction
open ThreePrimes

theorem ThreePrimes.S_cube_mul_e (N M j : ℕ) :
    S N (j / M) ^ 3 * e (-(N * j / M)) =
      ∑ a ∈ Icc 1 N, ∑ b ∈ Icc 1 N, ∑ c ∈ Icc 1 N,
        ((Λ a * Λ b * Λ c : ℝ) : ℂ) * e (((a : ℝ) + b + c - N) * j / M) := by sorry
