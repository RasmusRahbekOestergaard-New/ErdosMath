import Mathlib
import Definitions.Def_EH_LargeModuli
import Definitions.Def_EH_Conductor
import Definitions.Def_EH_SiegelWalfisz
import Definitions.Def_EH_PartialSummation

open Finset ArithmeticFunction

namespace ElliottHalberstam

/-- The Siegel–Walfisz theorem for character sums (a statement; proved in `SiegelWalfiszChar.lean` and `SiegelTheorem.lean`). -/
def SiegelWalfiszCharStatement : Prop :=
  ∀ A : ℝ, 0 < A → ∃ C > (0 : ℝ), ∀ x : ℝ, 2 < x → ∀ q : ℕ, 1 ≤ q →
    (q : ℝ) ≤ Real.log x ^ A → ∀ χ : DirichletCharacter ℂ q, χ ≠ 1 →
      ‖psiChar x χ‖ ≤ C * x / Real.log x ^ A

end ElliottHalberstam
