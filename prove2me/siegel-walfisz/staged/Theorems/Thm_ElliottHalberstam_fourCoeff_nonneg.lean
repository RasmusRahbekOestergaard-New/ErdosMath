import Mathlib
import Definitions.Def_EH_SiegelCoefficients

open ArithmeticFunction hiding log
open scoped ComplexOrder
open DirichletCharacter LSeries
open scoped LSeries.notation
open ElliottHalberstam
variable {q1 q2 q3 : ℕ}

theorem ElliottHalberstam.fourCoeff_nonneg {χ1 : DirichletCharacter ℂ q1} {χ2 : DirichletCharacter ℂ q2}
    {χ3 : DirichletCharacter ℂ q3} (hχ1 : χ1 ^ 2 = 1) (hχ2 : χ2 ^ 2 = 1)
    (h3 : ∀ n : ℕ, χ3 n = χ1 n * χ2 n) (n : ℕ) : 0 ≤ fourCoeff χ1 χ2 χ3 n := by sorry
