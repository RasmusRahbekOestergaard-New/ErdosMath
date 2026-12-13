import Mathlib
import Definitions.Def_EH_TypeI

open Finset ArithmeticFunction
open scoped ArithmeticFunction.Moebius ArithmeticFunction.zeta
open ElliottHalberstam
variable {q : ℕ}

theorem ElliottHalberstam.twist_mul (χ : DirichletCharacter ℂ q) (f g : ArithmeticFunction ℝ) :
    twist χ (f * g) = twist χ f * twist χ g := by sorry
