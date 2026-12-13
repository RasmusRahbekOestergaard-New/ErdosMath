import Mathlib
import Definitions.Def_EH_Basic
import Definitions.Def_EH_CharacterExpansion

open Finset ArithmeticFunction
variable {q : ℕ} [NeZero q]

theorem ElliottHalberstam.psiChar_eq_sum_psiMod (χ : DirichletCharacter ℂ q) (x : ℝ) :
    psiChar x χ = ∑ a : (ZMod q)ˣ, χ a * (psiMod x q a : ℂ) := by sorry
