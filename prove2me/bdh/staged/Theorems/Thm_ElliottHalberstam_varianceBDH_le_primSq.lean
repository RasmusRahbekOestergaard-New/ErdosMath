import Mathlib
import Definitions.Def_BDH_BarbanDavenportHalberstam

open Finset ArithmeticFunction
open ElliottHalberstam
open scoped Classical

theorem ElliottHalberstam.varianceBDH_le_primSq {x : ℝ} (hx : 2 < x) {Q : ℕ} (hQ : (Q : ℝ) ≤ x) :
    varianceBDH x Q ≤
      2 * ∑ k ∈ Icc 1 Q, ((k.totient : ℝ))⁻¹ *
          ∑ d ∈ Icc 2 (Q / k), ((d.totient : ℝ))⁻¹ * primSq x d +
        18 * Real.log x ^ 4 * Q := by sorry
