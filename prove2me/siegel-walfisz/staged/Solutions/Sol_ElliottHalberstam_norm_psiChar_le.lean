import Mathlib
import Definitions.Def_EH_Basic
import Definitions.Def_EH_CharacterExpansion
import Theorems.Thm_ElliottHalberstam_psiChar_eq_sum_units

open Finset ArithmeticFunction
open ElliottHalberstam
variable {q : ℕ} [NeZero q]
open ElliottHalberstam in
theorem solution {χ : DirichletCharacter ℂ q} (hχ : χ ≠ 1) (x : ℝ) :
    ‖psiChar x χ‖ ≤ q.totient * EPsi x q := by
  rw [psiChar_eq_sum_units hχ]
  refine (norm_sum_le _ _).trans ?_
  calc ∑ a : (ZMod q)ˣ, ‖χ a * ((psiMod x q a - Chebyshev.psi x / (q.totient : ℝ) : ℝ) : ℂ)‖
      ≤ ∑ _a : (ZMod q)ˣ, EPsi x q := by
        refine sum_le_sum fun a _ ↦ ?_
        rw [norm_mul, χ.unit_norm_eq_one a, one_mul, Complex.norm_real, Real.norm_eq_abs]
        exact le_ciSup (f := fun a : (ZMod q)ˣ ↦
          |psiMod x q a - Chebyshev.psi x / (q.totient : ℝ)|) (Set.finite_range _).bddAbove a
    _ = q.totient * EPsi x q := by
        rw [sum_const, card_univ, ZMod.card_units_eq_totient, nsmul_eq_mul]
