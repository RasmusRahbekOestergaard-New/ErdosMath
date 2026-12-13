import Mathlib
import Definitions.Def_TP_ThreePrimes_Assembly

open Finset ArithmeticFunction ElliottHalberstam
open scoped ArithmeticFunction.Moebius Classical
open ThreePrimes

theorem ThreePrimes.M_R_ge {N M L P : ℕ} (hM : 2 * N < M) (hP : 1 ≤ P) (hLP : 2 * L * P ^ 2 < N)
    (hL : 1 ≤ L) {Smax δ : ℝ} (hS0 : 0 ≤ Smax) (hδ0 : 0 ≤ δ)
    (hmin : ∀ j ∈ minor M N L P, ‖S N (j / M)‖ ≤ Smax)
    (hmaj : ∀ x ∈ arcIdx P, ∀ j ∈ arc M N L x,
      ‖S N (j / M) - cq x.1 * T N (j / M - x.2 / x.1)‖ ≤ δ) :
    M * K3 N * (∑ q ∈ Icc 1 P, cq q ^ 3 * ram q (-(N : ℤ))).re -
        (Smax * (M * Lambda2 N) + P ^ 2 * (3 / 2 * δ * (M * Lambda2 N + M * N)) +
          P ^ 2 * (N / (2 * L) * (M * N))) ≤ M * R N := by sorry
