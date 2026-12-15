import Mathlib
import Definitions.Def_EH_LargeConductor
import Theorems.Thm_ElliottHalberstam_smallConductorWave_le

section
open Finset
open scoped Classical

namespace ElliottHalberstam

theorem primitiveWave_split (x : ℝ) (D : ℕ) {q : ℕ} [NeZero q] (a : (ZMod q)ˣ) :
    primitiveWave x a = smallConductorWave x D a + largeConductorWave x D a := by
  unfold primitiveWave smallConductorWave largeConductorWave
  symm
  simpa only [not_le] using sum_filter_add_sum_filter_not
    (univ.erase (1 : DirichletCharacter ℂ q)) (fun χ ↦ χ.conductor ≤ D)
    (fun χ ↦ (starRingEnd ℂ) (χ a) * psiChar x χ.primitiveCharacter)

end ElliottHalberstam
end

open Finset
open scoped Classical
open ElliottHalberstam
theorem solution (x : ℝ) (D : ℕ) {q : ℕ} [NeZero q] :
    |EPrimitive x q - ELarge x D q| ≤ smallConductorMass x D q := by
  let F := fun a : (ZMod q)ˣ ↦ ‖primitiveWave x a‖ / (q.totient : ℝ)
  let G := fun a : (ZMod q)ˣ ↦ ‖largeConductorWave x D a‖ / (q.totient : ℝ)
  have he : EPrimitive x q = ⨆ a, F a := by rw [EPrimitive, dif_neg (NeZero.ne q)]
  have hl : ELarge x D q = ⨆ a, G a := by rw [ELarge, dif_neg (NeZero.ne q)]
  have hb (a : (ZMod q)ˣ) : |F a - G a| ≤ smallConductorMass x D q := by
    unfold F G
    rw [← sub_div, abs_div, abs_of_nonneg (Nat.cast_nonneg q.totient : (0 : ℝ) ≤ _)]
    refine le_trans (div_le_div_of_nonneg_right (abs_norm_sub_norm_le _ _) (Nat.cast_nonneg _)) ?_
    rw [primitiveWave_split x D a, add_sub_cancel_right]
    exact smallConductorWave_le x D a
  rw [he, hl, abs_sub_le_iff]
  constructor
  · rw [sub_le_iff_le_add]
    refine ciSup_le fun a ↦ ?_
    linarith [(abs_sub_le_iff.mp (hb a)).1, le_ciSup (Set.finite_range G).bddAbove a]
  · rw [sub_le_iff_le_add]
    refine ciSup_le fun a ↦ ?_
    linarith [(abs_sub_le_iff.mp (hb a)).2, le_ciSup (Set.finite_range F).bddAbove a]
