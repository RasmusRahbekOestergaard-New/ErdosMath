import Mathlib
import Definitions.Def_TP_ThreePrimes_CircleMethod

open Finset Complex ArithmeticFunction
open ThreePrimes

theorem ThreePrimes.circle_identity {N M : ℕ} (hM : 2 * N < M) :
    (M : ℂ) * R N = ∑ j ∈ range M, S N (j / M) ^ 3 * e (-(N * j / M)) := by sorry
