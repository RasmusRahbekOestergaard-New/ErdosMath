import Mathlib
import Definitions.Def_EH_BasicMore
import Definitions.Def_EH_CharacterExpansion

open Finset ArithmeticFunction
open ElliottHalberstam

theorem ElliottHalberstam.psiMod_eq_sum_characters {q : ℕ} [NeZero q] (x : ℝ) (a : (ZMod q)ˣ) :
    (psiMod x q a : ℂ) =
      (∑ χ : DirichletCharacter ℂ q, (starRingEnd ℂ) (χ a) * psiChar x χ) / q.totient := by sorry
