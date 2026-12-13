import Mathlib
import Definitions.Def_EH_Basic
import Definitions.Def_EH_CharacterExpansion
import Theorems.Thm_ElliottHalberstam_sum_conj_char_mul_char

open Finset ArithmeticFunction
open ElliottHalberstam
open ElliottHalberstam in
theorem solution {q : ℕ} [NeZero q] (x : ℝ) (a : (ZMod q)ˣ) :
    (q.totient : ℂ) * (psiMod x q a : ℂ) =
      ∑ χ : DirichletCharacter ℂ q, (starRingEnd ℂ) (χ a) * psiChar x χ := by
  simp only [psiChar, mul_sum]
  rw [sum_comm, psiMod, Complex.ofReal_sum, sum_filter, mul_sum]
  refine sum_congr rfl fun n _ ↦ ?_
  have h := sum_conj_char_mul_char (a : ZMod q) (n : ZMod q)
  calc _ = (Λ n : ℂ) * ∑ χ : DirichletCharacter ℂ q,
        (starRingEnd ℂ) (χ a) * χ (n : ZMod q) := by
        rw [h]
        by_cases hn : (n : ZMod q) = a
        · simp [hn, a.isUnit, mul_comm]
        · have hn' : ¬ ((a : ZMod q) = n) := fun h ↦ hn h.symm
          simp [hn, hn']
    _ = _ := by rw [mul_sum]; exact sum_congr rfl fun χ _ ↦ by ring
