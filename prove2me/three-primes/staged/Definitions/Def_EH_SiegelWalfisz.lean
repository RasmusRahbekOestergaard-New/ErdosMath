import Mathlib
import Definitions.Def_EH_Basic

namespace ElliottHalberstam

/-- The Siegel–Walfisz theorem (a statement; proved in `SiegelTheorem.lean`, `siegelWalfisz`): for every `A > 0` there is `C > 0`
with `E_ψ(x; q) ≤ C x / (log x)^A` for all real `x > 2` and all `q ≥ 1`. -/
def SiegelWalfiszStatement : Prop :=
  ∀ A : ℝ, 0 < A → ∃ C > (0 : ℝ), ∀ x : ℝ, 2 < x → ∀ q : ℕ, 1 ≤ q →
    EPsi x q ≤ C * x / Real.log x ^ A

end ElliottHalberstam
