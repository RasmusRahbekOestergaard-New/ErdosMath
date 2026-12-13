import Mathlib
import Definitions.Def_EH_SiegelCoefficients

open ArithmeticFunction hiding log
open scoped ComplexOrder
open DirichletCharacter LSeries
open scoped LSeries.notation
open ElliottHalberstam
variable {q1 q2 q3 : ℕ}

theorem ElliottHalberstam.LSeries_fourCoeff [NeZero q1] [NeZero q2] [NeZero q3] (χ1 : DirichletCharacter ℂ q1)
    (χ2 : DirichletCharacter ℂ q2) (χ3 : DirichletCharacter ℂ q3) {s : ℂ} (hs : 1 < s.re) :
    LSeries ↗(fourCoeff χ1 χ2 χ3) s
      = riemannZeta s * (LFunction χ1 s * (LFunction χ2 s * LFunction χ3 s)) := by sorry
