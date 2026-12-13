import Mathlib
import Definitions.Def_BDH_BarbanDavenportHalberstam

open Finset ArithmeticFunction
open ElliottHalberstam
open scoped Classical

theorem ElliottHalberstam.sum_divisors_weight_le_prime (Q : ℕ) (P : ℕ → ℝ) (hP : ∀ d, 0 ≤ P d) :
    ∑ q ∈ Icc 1 Q, ((q.totient : ℝ))⁻¹ * ∑ d ∈ q.divisors with 2 ≤ d, P d ≤
      ∑ k ∈ Icc 1 Q, ((k.totient : ℝ))⁻¹ *
        ∑ d ∈ Icc 2 (Q / k), ((d.totient : ℝ))⁻¹ * P d := by sorry
