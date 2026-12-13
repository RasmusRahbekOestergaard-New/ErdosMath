import Mathlib
import Definitions.Def_EH_Basic
import Definitions.Def_EH_CharacterExpansion

open Finset ArithmeticFunction

theorem ElliottHalberstam.totient_mul_abs_psiMod_sub_le {q : ℕ} [NeZero q] (x : ℝ) (a : (ZMod q)ˣ) :
    (q.totient : ℝ) * |psiMod x q a - Chebyshev.psi x / (q.totient : ℝ)| ≤
      ‖psiChar x (1 : DirichletCharacter ℂ q) - (Chebyshev.psi x : ℂ)‖ +
        ∑ χ ∈ (univ.erase (1 : DirichletCharacter ℂ q)), ‖psiChar x χ‖ := by sorry
