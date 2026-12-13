import Mathlib
import Definitions.Def_EH_Basic
import Definitions.Def_EH_CharacterExpansion

open Finset ArithmeticFunction
open scoped Classical

theorem ElliottHalberstam.EPsi_le_primitive {q : ℕ} [NeZero q] (x : ℝ) :
    EPsi x q ≤ ((q.totient : ℝ))⁻¹ *
        ∑ χ ∈ (univ.erase (1 : DirichletCharacter ℂ q)), ‖psiChar x χ.primitiveCharacter‖ +
      q * Real.log (⌊x⌋₊ : ℝ) := by sorry
