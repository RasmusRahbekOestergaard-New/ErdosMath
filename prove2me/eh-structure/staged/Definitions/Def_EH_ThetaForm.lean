import Mathlib

open Finset Real ArithmeticFunction

namespace ElliottHalberstam

/-- The Elliott–Halberstam conjecture in the `ϑ` form (open). -/
def ElliottHalberstamConjectureTheta : Prop :=
  ∀ θ : ℝ, θ < 1 → EHLevelTheta θ

end ElliottHalberstam
