import Mathlib
import Definitions.Def_EH_Basic
import Definitions.Def_EH_CharacterExpansion

open Finset ArithmeticFunction

theorem ElliottHalberstam.totient_mul_psiMod {q : ℕ} [NeZero q] (x : ℝ) (a : (ZMod q)ˣ) :
    (q.totient : ℂ) * (psiMod x q a : ℂ) =
      ∑ χ : DirichletCharacter ℂ q, (starRingEnd ℂ) (χ a) * psiChar x χ := by sorry
