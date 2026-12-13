import Mathlib
import Definitions.Def_BDH_BarbanDavenportHalberstam
import Theorems.Thm_ElliottHalberstam_sum_characters_normSq
import Theorems.Thm_ElliottHalberstam_sum_isUnit_eq
import Theorems.Thm_ElliottHalberstam_sum_char_mul_dev

open Finset ArithmeticFunction
open ElliottHalberstam
open scoped Classical
theorem solution {q : ℕ} [NeZero q] (x : ℝ) :
    (q.totient : ℝ) * ∑ a ∈ range q with Nat.Coprime a q,
        (psiMod x q a - Chebyshev.psi x / (q.totient : ℝ)) ^ 2 =
      ∑ χ : DirichletCharacter ℂ q, ‖bdhCoeff x χ‖ ^ 2 := by
  classical
  have h := sum_characters_normSq (q := q)
    (fun j ↦ (psiMod x q j : ℂ) - (Chebyshev.psi x : ℂ) / q.totient)
  simp only [sum_char_mul_dev] at h
  rw [h, ← sum_isUnit_eq (fun j : ZMod q ↦ (psiMod x q j - Chebyshev.psi x / (q.totient : ℝ)) ^ 2)]
  congr 1
  refine sum_congr rfl fun j _ ↦ ?_
  rw [← Complex.ofReal_natCast, ← Complex.ofReal_div, ← Complex.ofReal_sub, Complex.norm_real,
    Real.norm_eq_abs, sq_abs]
