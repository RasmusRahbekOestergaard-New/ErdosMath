import Mathlib
import Definitions.Def_KL_Basic

section
open Finset

namespace Kloosterman

variable {q : ℕ} [NeZero q]

/-- `|e(x/q)| = 1`. -/
theorem norm_stdAddChar (x : ZMod q) : ‖ZMod.stdAddChar x‖ = 1 := by
  rw [ZMod.stdAddChar_apply]; exact Circle.norm_coe _

/-- The conjugate of `e(x/q)` is `e(−x/q)`. -/
theorem conj_stdAddChar (x : ZMod q) :
    (starRingEnd ℂ) (ZMod.stdAddChar x) = ZMod.stdAddChar (-x) := by
  rw [← Complex.inv_eq_conj (norm_stdAddChar x), AddChar.map_neg_eq_inv]

/-- Kloosterman sums are real: `K(a, b)` equals its complex conjugate. -/
theorem conj_kloosterman (a b : ZMod q) :
    (starRingEnd ℂ) (kloosterman a b) = kloosterman a b := by
  unfold kloosterman
  rw [map_sum]
  refine Fintype.sum_equiv (Equiv.neg _) _ _ fun x ↦ ?_
  rw [conj_stdAddChar]
  congr 1
  simp only [Equiv.neg_apply, Units.val_neg, inv_neg]
  ring

end Kloosterman
end

open Finset
open Kloosterman
variable {q : ℕ} [NeZero q]
theorem solution (a b : ZMod q) : (kloosterman a b).im = 0 :=
  Complex.conj_eq_iff_im.1 (conj_kloosterman a b)
