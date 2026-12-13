import Mathlib
import Definitions.Def_EH_CharacterExpansion

open Finset ArithmeticFunction
open ElliottHalberstam

theorem ElliottHalberstam.norm_psiChar_sub_primitive_le {q : ℕ} (χ : DirichletCharacter ℂ q) (x : ℝ) :
    ‖psiChar x χ - psiChar x χ.primitiveCharacter‖ ≤
      ∑ n ∈ Ioc (0 : ℕ) ⌊x⌋₊ with ¬ Nat.Coprime n q, Λ n := by sorry
