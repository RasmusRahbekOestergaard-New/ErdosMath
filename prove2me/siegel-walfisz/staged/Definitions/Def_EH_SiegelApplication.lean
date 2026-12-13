import Mathlib
import Definitions.Def_EH_LFunctionStrip
import Definitions.Def_EH_SiegelCoefficients

open Finset Filter Topology
open ArithmeticFunction hiding log
open scoped ComplexOrder LSeries.notation
open DirichletCharacter

namespace ElliottHalberstam

/-- The entire function `(s − 1) ζ(s)`. -/
noncomputable def zetaEntire : ℂ → ℂ := LFunctionTrivChar₁ 1

end ElliottHalberstam
