import Mathlib

open Finset

theorem ElliottHalberstam.sum_inv_totient_multiples_le {d : ℕ} (hd : 0 < d) (Q : ℕ) :
    ∑ q ∈ Icc 1 Q with d ∣ q, ((q.totient : ℝ))⁻¹ ≤
      ((d.totient : ℝ))⁻¹ * ∑ k ∈ Icc 1 Q, ((k.totient : ℝ))⁻¹ := by sorry
