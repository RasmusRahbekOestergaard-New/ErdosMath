import Mathlib
import Definitions.Def_EH_Basic
import Definitions.Def_EH_CharacterExpansion
import Theorems.Thm_ElliottHalberstam_totient_mul_abs_psiMod_sub_le

open Finset ArithmeticFunction
open ElliottHalberstam
open ElliottHalberstam in
theorem solution {q : ℕ} [NeZero q] (x : ℝ) :
    (q.totient : ℝ) * EPsi x q ≤
      ‖psiChar x (1 : DirichletCharacter ℂ q) - (Chebyshev.psi x : ℂ)‖ +
        ∑ χ ∈ (univ.erase (1 : DirichletCharacter ℂ q)), ‖psiChar x χ‖ := by
  have hφ : (0 : ℝ) < q.totient := by exact_mod_cast Nat.totient_pos.2 (NeZero.pos q)
  have : Nonempty (ZMod q)ˣ := ⟨1⟩
  rw [← le_div_iff₀' hφ]
  refine ciSup_le fun a ↦ ?_
  rw [le_div_iff₀' hφ]
  exact totient_mul_abs_psiMod_sub_le x a
