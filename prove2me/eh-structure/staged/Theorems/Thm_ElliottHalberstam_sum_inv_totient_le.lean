import Mathlib

open Finset

theorem ElliottHalberstam.sum_inv_totient_le (Q : ℕ) :
    ∑ q ∈ Icc 1 Q, ((q.totient : ℝ))⁻¹ ≤ ((Nat.log 2 Q : ℝ) + 1) * (1 + Real.log Q) := by sorry
