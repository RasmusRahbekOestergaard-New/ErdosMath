import Mathlib
import Definitions.Def_TP_ThreePrimes_CircleShift

open Finset ArithmeticFunction ElliottHalberstam
open ThreePrimes

theorem ThreePrimes.T_cube_identity {N M : ℕ} (hM : 2 * N < M) (θ : ℝ) :
    ∑ j ∈ range M, T N (j / M - θ) ^ 3 * e (-(N * (j / M - θ))) = M * K3 N := by sorry
