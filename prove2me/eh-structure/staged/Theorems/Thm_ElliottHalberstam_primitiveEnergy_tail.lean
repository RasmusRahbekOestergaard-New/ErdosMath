import Mathlib
import Definitions.Def_EH_CharacterDiagonal

open Finset ArithmeticFunction
open scoped Classical
open ElliottHalberstam

theorem ElliottHalberstam.primitiveEnergy_tail {x : ℝ} (hx : 2 < x) {R : ℕ} (hR : 1 ≤ R) (Q : ℕ) :
    ∑ d ∈ Ioc R Q, (d.totient : ℝ)⁻¹ * primitiveEnergy x d ≤
      (Nat.log 2 Q + 1 : ℕ) * ((8 * x / R + 20 * Q) * (x * Real.log x ^ 2)) := by sorry
