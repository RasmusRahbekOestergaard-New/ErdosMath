import Mathlib
import Definitions.Def_TP_ThreePrimes_CircleShift

open Finset ArithmeticFunction ElliottHalberstam
open ThreePrimes

theorem ThreePrimes.T_parseval {N M : ℕ} (hM : N < M) (θ : ℝ) :
    ∑ j ∈ range M, ‖T N (j / M - θ)‖ ^ 2 = M * N := by sorry
