import Mathlib
import Definitions.Def_EH_SiegelApplication
import Theorems.Thm_ElliottHalberstam_LFunction_ofReal_im
import Theorems.Thm_ElliottHalberstam_exists_zero_of_re_neg

open Finset Filter Topology
open ArithmeticFunction hiding log
open scoped ComplexOrder LSeries.notation
open DirichletCharacter
open ElliottHalberstam
variable {q : ℕ} [NeZero q]
theorem solution {χ : DirichletCharacter ℂ q} (hχ : χ ≠ 1) (hχ2 : χ ^ 2 = 1) :
    ∃ l > (0 : ℝ), LFunction χ 1 = (l : ℂ) := by
  have him : (LFunction χ 1).im = 0 := by
    have := LFunction_ofReal_im hχ hχ2 (σ := 1) one_pos
    simpa using this
  have heq : LFunction χ 1 = (((LFunction χ 1).re : ℝ) : ℂ) :=
    Complex.ext (by simp) (by simp [him])
  refine ⟨(LFunction χ 1).re, ?_, heq⟩
  have hne : (LFunction χ 1).re ≠ 0 := by
    intro h
    exact LFunction_apply_one_ne_zero hχ (by rw [heq, h]; simp)
  by_contra hneg
  rw [not_lt] at hneg
  have hlt : (LFunction χ ((1 : ℝ) : ℂ)).re < 0 := by
    simpa using lt_of_le_of_ne hneg hne
  obtain ⟨β₁, h1, h2, -⟩ := exists_zero_of_re_neg hχ hχ2 one_pos hlt
  linarith
