import Mathlib

open Finset ArithmeticFunction

theorem ElliottHalberstam.sum_inv_totient_le_sq {x : ℝ} (hx : 2 < x) {Q : ℕ} (hQ : (Q : ℝ) ≤ x) :
    ∑ k ∈ Icc 1 Q, ((k.totient : ℝ))⁻¹ ≤ 8 * Real.log x ^ 2 := by sorry
