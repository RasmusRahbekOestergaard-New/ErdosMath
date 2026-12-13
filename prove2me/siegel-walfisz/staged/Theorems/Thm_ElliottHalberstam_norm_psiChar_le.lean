import Mathlib
import Definitions.Def_EH_Basic
import Definitions.Def_EH_CharacterExpansion

open Finset ArithmeticFunction
variable {q : ℕ} [NeZero q]

theorem ElliottHalberstam.norm_psiChar_le {χ : DirichletCharacter ℂ q} (hχ : χ ≠ 1) (x : ℝ) :
    ‖psiChar x χ‖ ≤ q.totient * EPsi x q := by sorry
