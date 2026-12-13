import Mathlib
import Definitions.Def_TP_ThreePrimes_CircleMethod

open Finset Complex ArithmeticFunction
open ThreePrimes

theorem ThreePrimes.parseval {N M : ℕ} (hM : N < M) :
    ∑ j ∈ range M, ‖S N (j / M)‖ ^ 2 = M * ∑ n ∈ Icc 1 N, Λ n ^ 2 := by sorry
