import Mathlib
import Definitions.Def_EH_BasicMore
import Definitions.Def_EH_Basic

open Finset Real

namespace ElliottHalberstam

/-- **Friedlander–Granville** [FG89], as a statement (not proved here): for every `B > 0` the
Elliott–Halberstam bound already fails with the sum over `q ≤ x / (log x)^B`. This, rather than
`FriedlanderGranvilleStatement`, is the real content of their theorem. -/
def FriedlanderGranvilleStrongStatement : Prop :=
  ∀ B : ℝ, 0 < B → ¬ ∀ A : ℝ, 0 < A → ∃ C > (0 : ℝ), ∀ x : ℕ, 2 < x →
    ∑ q ∈ Icc 1 ⌊(x : ℝ) / Real.log x ^ B⌋₊, E x q ≤ C * x / Real.log x ^ A

end ElliottHalberstam
