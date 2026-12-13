import Mathlib
import Definitions.Def_EH_Basic
import Definitions.Def_EH_CharacterExpansion

open Finset ArithmeticFunction
open scoped Classical

theorem ElliottHalberstam.sum_EPsi_le_primitive (x : ℝ) (Q : ℕ) :
    ∑ q ∈ Icc 1 Q, EPsi x q ≤
      (∑ k ∈ Icc 1 Q, ((k.totient : ℝ))⁻¹) *
        ∑ d ∈ Icc 2 Q, ((d.totient : ℝ))⁻¹ *
          ∑ χ : DirichletCharacter ℂ d with χ.IsPrimitive, ‖psiChar x χ‖ +
      (Q : ℝ) ^ 2 * Real.log (⌊x⌋₊ : ℝ) := by sorry
