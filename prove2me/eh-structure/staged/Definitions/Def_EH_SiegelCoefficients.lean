import Mathlib
import Definitions.Def_EH_LFunctionLowerBounds

open ArithmeticFunction hiding log
open scoped ComplexOrder
open DirichletCharacter LSeries
open scoped LSeries.notation

namespace ElliottHalberstam

variable {q1 q2 q3 : ℕ}

/-- The coefficients of `ζ(s) L(s, χ₁) L(s, χ₂) L(s, χ₃)`. -/
noncomputable def fourCoeff (χ1 : DirichletCharacter ℂ q1) (χ2 : DirichletCharacter ℂ q2)
    (χ3 : DirichletCharacter ℂ q3) : ArithmeticFunction ℂ :=
  zetaMul χ1 * (toArithmeticFunction (χ2 ·) * toArithmeticFunction (χ3 ·))

end ElliottHalberstam
