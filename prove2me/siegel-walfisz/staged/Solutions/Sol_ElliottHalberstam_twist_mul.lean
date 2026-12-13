import Mathlib
import Definitions.Def_EH_TypeI

open Finset ArithmeticFunction
open scoped ArithmeticFunction.Moebius ArithmeticFunction.zeta
open ElliottHalberstam
variable {q : ℕ}
open ElliottHalberstam in
theorem solution (χ : DirichletCharacter ℂ q) (f g : ArithmeticFunction ℝ) :
    twist χ (f * g) = twist χ f * twist χ g := by
  ext n
  simp only [twist_apply, mul_apply, Complex.ofReal_sum, sum_mul]
  refine sum_congr rfl fun x hx ↦ ?_
  have hn : x.1 * x.2 = n := (Nat.mem_divisorsAntidiagonal.1 hx).1
  rw [← hn]
  push_cast
  rw [map_mul]
  ring
