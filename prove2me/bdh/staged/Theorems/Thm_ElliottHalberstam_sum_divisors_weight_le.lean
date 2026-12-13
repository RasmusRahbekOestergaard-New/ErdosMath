import Mathlib
import Definitions.Def_EH_Conductor

open Finset
open ElliottHalberstam

theorem ElliottHalberstam.sum_divisors_weight_le (Q : ℕ) (P : ℕ → ℝ) (hP : ∀ d, 0 ≤ P d) :
    ∑ q ∈ Icc 1 Q, ((q.totient : ℝ))⁻¹ * ∑ d ∈ q.divisors with 2 ≤ d, P d ≤
      (∑ k ∈ Icc 1 Q, ((k.totient : ℝ))⁻¹) * ∑ d ∈ Icc 2 Q, ((d.totient : ℝ))⁻¹ * P d := by sorry
