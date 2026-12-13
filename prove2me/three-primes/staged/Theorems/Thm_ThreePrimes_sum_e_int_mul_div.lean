import Mathlib
import Definitions.Def_TP_ThreePrimes_CircleMethod

open Finset Complex ArithmeticFunction
open ThreePrimes

theorem ThreePrimes.sum_e_int_mul_div {M : ℕ} (hM : 0 < M) (k : ℤ) :
    ∑ j ∈ range M, e (k * j / M) = if (M : ℤ) ∣ k then (M : ℂ) else 0 := by sorry
