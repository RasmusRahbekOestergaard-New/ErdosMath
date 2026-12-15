import Mathlib
import Definitions.Def_EH_CharacterDiagonal

open Finset ArithmeticFunction
open scoped Classical
open ElliottHalberstam

theorem ElliottHalberstam.primitiveEnergy_block {x : ℝ} (hx : 2 < x) {R M Q : ℕ}
    (hR : 1 ≤ R) (hRM : R ≤ M) (hMQ : M ≤ Q) :
    ∑ d ∈ Ioc M (2 * M), (d.totient : ℝ)⁻¹ * primitiveEnergy x d ≤
      (8 * x / R + 20 * Q) * (x * Real.log x ^ 2) := by sorry
