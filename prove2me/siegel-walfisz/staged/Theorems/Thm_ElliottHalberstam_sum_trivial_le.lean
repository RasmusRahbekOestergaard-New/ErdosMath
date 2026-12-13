import Mathlib

open Finset Real ArithmeticFunction

theorem ElliottHalberstam.sum_trivial_le {n N Q : ℕ} (hN : 1 ≤ N) (hQ : Q ≤ N + 1) {c : ℝ}
    (hc0 : 0 ≤ c) (hc : c ≤ 2 + Real.log N) :
    ∑ q ∈ Icc 1 Q, (c * ((n : ℝ) / q + 1) + 2 * n * ((q.totient : ℝ))⁻¹) ≤
      5 * (2 + Real.log N) ^ 3 * (n + Q) := by sorry
