import Mathlib
import Definitions.Def_EH_Decoupling

section
open Finset

namespace ElliottHalberstam

section additive

variable {P : ℕ} [NeZero P]

theorem one_sub_stdAddChar_ne_zero {t : ZMod P} (ht : t ≠ 0) :
    (1 : ℂ) - ZMod.stdAddChar (-t) ≠ 0 := by
  intro h
  have h1 : ZMod.stdAddChar (-t) = (1 : ℂ) := (sub_eq_zero.1 h).symm
  have h2 := ZMod.injective_stdAddChar (N := P) (h1.trans (AddChar.map_zero_eq_one _).symm)
  exact ht (neg_eq_zero.1 h2)

end additive

end ElliottHalberstam
end

open Finset
open ElliottHalberstam
variable {P : ℕ} [NeZero P]
theorem solution {t : ZMod P} (ht : t ≠ 0) (K : ℕ) :
    ∑ j ∈ range (K + 1), ZMod.stdAddChar (-(t * (j : ZMod P))) =
      (1 - ZMod.stdAddChar (-(t * ((K + 1 : ℕ) : ZMod P)))) *
        (1 - ZMod.stdAddChar (-t) : ℂ)⁻¹ := by
  have hpow : ∀ j : ℕ, (ZMod.stdAddChar (-(t * (j : ZMod P))) : ℂ) =
      ZMod.stdAddChar (-t) ^ j := fun j ↦ by
    rw [← AddChar.map_nsmul_eq_pow]; congr 1; simp [nsmul_eq_mul]; ring
  simp_rw [hpow]
  rw [eq_mul_inv_iff_mul_eq₀ (one_sub_stdAddChar_ne_zero ht), mul_comm]
  exact mul_neg_geom_sum _ _
