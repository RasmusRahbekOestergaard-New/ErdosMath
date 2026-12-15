import Mathlib
import Definitions.Def_EH_CharacterDiagonal

open Finset ArithmeticFunction
open scoped Classical
open ElliottHalberstam

theorem ElliottHalberstam.sum_characterDiagonal_le (x : ℝ) (D Q : ℕ) :
    ∑ q ∈ Icc 1 Q, (q.totient : ℝ)⁻¹ * characterDiagonal x D q ≤
      (∑ k ∈ Icc 1 Q, (k.totient : ℝ)⁻¹) *
        ∑ d ∈ Ioc (max 1 D) Q, (d.totient : ℝ)⁻¹ * primitiveEnergy x d := by sorry
