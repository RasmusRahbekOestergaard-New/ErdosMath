import Mathlib
import Definitions.Def_EH_Basic
import Definitions.Def_EH_CharacterExpansion

open Finset ArithmeticFunction

theorem ElliottHalberstam.totient_mul_EPsi_le {q : ℕ} [NeZero q] (x : ℝ) :
    (q.totient : ℝ) * EPsi x q ≤
      ‖psiChar x (1 : DirichletCharacter ℂ q) - (Chebyshev.psi x : ℂ)‖ +
        ∑ χ ∈ (univ.erase (1 : DirichletCharacter ℂ q)), ‖psiChar x χ‖ := by sorry
