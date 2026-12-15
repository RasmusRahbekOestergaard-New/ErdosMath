import Mathlib
import Definitions.Def_EH_Basic

open Finset Real ArithmeticFunction

namespace ElliottHalberstam

/-- The endpoint statement, in the shape used by formal-conjectures: the bound fails when the sum
runs over all `q ≤ x`. Proved in `ElliottHalberstam/Endpoint.lean`
(`friedlanderGranvilleStatement`); it is elementary. The actual theorem of [FG89] is
`FriedlanderGranvilleStrongStatement` there. -/
def FriedlanderGranvilleStatement : Prop :=
  ¬ ∀ A : ℝ, 0 < A → ∃ C > (0 : ℝ), ∀ x : ℕ, 2 < x →
    ∑ q ∈ Icc 1 x, E x q ≤ C * x / Real.log x ^ A

end ElliottHalberstam
