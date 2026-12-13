import Mathlib
import Definitions.Def_EH_SiegelCoefficients

open ArithmeticFunction hiding log
open scoped ComplexOrder
open DirichletCharacter LSeries
open scoped LSeries.notation
open ElliottHalberstam
variable {q1 q2 q3 : ℕ}
theorem solution {χ1 : DirichletCharacter ℂ q1} {χ2 : DirichletCharacter ℂ q2}
    {χ3 : DirichletCharacter ℂ q3} (h3 : ∀ n : ℕ, χ3 n = χ1 n * χ2 n) (n : ℕ) :
    (toArithmeticFunction (χ2 ·) * toArithmeticFunction (χ3 ·)) n = χ2 n * zetaMul χ1 n := by
  rw [zetaMul, ArithmeticFunction.mul_apply, ArithmeticFunction.mul_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x hx ↦ ?_
  obtain ⟨hmul, hn⟩ := Nat.mem_divisorsAntidiagonal.mp hx
  have h1 : x.1 ≠ 0 := left_ne_zero_of_mul (hmul ▸ hn)
  have h2 : x.2 ≠ 0 := right_ne_zero_of_mul (hmul ▸ hn)
  simp only [toArithmeticFunction, ArithmeticFunction.coe_mk, h1, h2, if_false, natCoe_apply,
    zeta_apply, Nat.cast_one, one_mul, h3, ← hmul, Nat.cast_mul, map_mul]
  ring
