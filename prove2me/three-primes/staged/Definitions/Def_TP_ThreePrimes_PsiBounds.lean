import Mathlib
import Definitions.Def_EH_SiegelTheorem
import Definitions.Def_TP_ThreePrimes_MajorArcs

open Finset ArithmeticFunction ElliottHalberstam Filter Asymptotics
open scoped ArithmeticFunction.Moebius

namespace ThreePrimes

/-- **The prime number theorem with an error term**: `ψ(x) = x + O(x/(log x)^A)` for every
`A > 0`. -/
def PNTStatement : Prop :=
  ∀ A : ℝ, 0 < A → ∃ C > (0 : ℝ), ∀ x : ℝ, 2 < x → |Chebyshev.psi x - x| ≤ C * x / Real.log x ^ A

end ThreePrimes
