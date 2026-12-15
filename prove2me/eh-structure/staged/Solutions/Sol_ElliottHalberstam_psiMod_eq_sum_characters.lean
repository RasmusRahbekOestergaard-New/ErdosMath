import Mathlib
import Definitions.Def_EH_BasicMore
import Definitions.Def_EH_CharacterExpansion
import Theorems.Thm_ElliottHalberstam_totient_mul_psiMod

open Finset ArithmeticFunction
open ElliottHalberstam
theorem solution {q : ℕ} [NeZero q] (x : ℝ) (a : (ZMod q)ˣ) :
    (psiMod x q a : ℂ) =
      (∑ χ : DirichletCharacter ℂ q, (starRingEnd ℂ) (χ a) * psiChar x χ) / q.totient := by
  have hφ : (q.totient : ℂ) ≠ 0 := by
    exact_mod_cast (Nat.totient_pos.2 (NeZero.pos q)).ne'
  rw [← totient_mul_psiMod, mul_div_cancel_left₀ _ hφ]
