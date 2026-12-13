import Mathlib
import Definitions.Def_EH_SiegelCoefficients

open ArithmeticFunction hiding log
open scoped ComplexOrder
open DirichletCharacter LSeries
open scoped LSeries.notation
open ElliottHalberstam
variable {q1 q2 q3 : ℕ}

theorem ElliottHalberstam.twist_mul_apply {χ1 : DirichletCharacter ℂ q1} {χ2 : DirichletCharacter ℂ q2}
    {χ3 : DirichletCharacter ℂ q3} (h3 : ∀ n : ℕ, χ3 n = χ1 n * χ2 n) (n : ℕ) :
    (toArithmeticFunction (χ2 ·) * toArithmeticFunction (χ3 ·)) n = χ2 n * zetaMul χ1 n := by sorry
