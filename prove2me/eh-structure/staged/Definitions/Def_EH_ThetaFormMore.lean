import Mathlib
import Definitions.Def_EH_BasicMore
import Definitions.Def_EH_ThetaForm

open Finset Real ArithmeticFunction

namespace ElliottHalberstam

/-- The Elliott–Halberstam conjecture in the `ϑ` form (open). -/
def ElliottHalberstamConjectureTheta : Prop :=
  ∀ θ : ℝ, θ < 1 → EHLevelTheta θ

end ElliottHalberstam
