import Mathlib
import Definitions.Def_EH_LargeConductor
import Theorems.Thm_ElliottHalberstam_ehLevelPsi_iff_ehLevelTheta
import Theorems.Thm_ElliottHalberstam_elliottHalberstamConjecture_iff_theta
import Theorems.Thm_ElliottHalberstam_bombieriVinogradovPsi
import Theorems.Thm_ElliottHalberstam_ehLevelPsi_iff_primitiveCancellation
import Theorems.Thm_ElliottHalberstam_primitiveBound_iff_largeConductorBound

section
open Finset Real ArithmeticFunction

namespace ElliottHalberstam

theorem EPsi_nonneg (x : ℝ) (q : ℕ) : 0 ≤ EPsi x q :=
  Real.iSup_nonneg fun _ ↦ abs_nonneg _

theorem sum_EPsi_mono {θ θ' : ℝ} (h : θ' ≤ θ) {x : ℝ} (hx : 1 ≤ x) :
    ∑ q ∈ Icc 1 ⌊x ^ θ'⌋₊, EPsi x q ≤ ∑ q ∈ Icc 1 ⌊x ^ θ⌋₊, EPsi x q :=
  sum_le_sum_of_subset_of_nonneg
    (Icc_subset_Icc_right (Nat.floor_le_floor (rpow_le_rpow_of_exponent_le hx h)))
    fun q _ _ ↦ EPsi_nonneg x q

theorem EHLevelPsi.mono {θ θ' : ℝ} (h : θ' ≤ θ) (hθ : EHLevelPsi θ) : EHLevelPsi θ' := by
  intro A hA
  obtain ⟨C, hC, hb⟩ := hθ A hA
  exact ⟨C, hC, fun x hx ↦ (sum_EPsi_mono h (by linarith)).trans (hb x hx)⟩

end ElliottHalberstam
end

section
open Finset Real ArithmeticFunction

namespace ElliottHalberstam

/-- The conjecture in the `ψ` form is equivalent to the conjecture in the `ϑ` form. -/
theorem elliottHalberstamConjecturePsi_iff_theta :
    ElliottHalberstamConjecturePsi ↔ ElliottHalberstamConjectureTheta :=
  forall₂_congr fun _ hθ ↦ ehLevelPsi_iff_ehLevelTheta hθ

end ElliottHalberstam
end

section
open Finset Real ArithmeticFunction

namespace ElliottHalberstam

/-- **The `π` form of the Elliott–Halberstam conjecture is equivalent to the `ψ` form.** -/
theorem elliottHalberstamConjecture_iff_psi :
    ElliottHalberstamConjecture ↔ ElliottHalberstamConjecturePsi :=
  elliottHalberstamConjecture_iff_theta.trans elliottHalberstamConjecturePsi_iff_theta.symm

end ElliottHalberstam
end

section
open Finset
open scoped Classical

namespace ElliottHalberstam

/-- At each fixed level the cutoff exponent can be prescribed in advance. -/
theorem ehLevelPsi_iff_largeConductor {θ B : ℝ} (hθ : θ < 1) (hB : 0 ≤ B) :
    EHLevelPsi θ ↔ ∀ A : ℝ, 0 < A → LargeConductorBound θ A B := by
  rw [ehLevelPsi_iff_primitiveCancellation hθ]
  exact ⟨fun h A hA ↦ (primitiveBound_iff_largeConductorBound hθ hA hB).mp (h A hA),
    fun h A hA ↦ (primitiveBound_iff_largeConductorBound hθ hA hB).mpr (h A hA)⟩

end ElliottHalberstam
end

open Finset
open scoped Classical
open ElliottHalberstam
theorem solution :
    ElliottHalberstamConjecture ↔
      ∀ θ : ℝ, 1 / 2 < θ → θ < 1 → ∀ A : ℝ, 0 < A →
        ∃ B : ℝ, 0 < B ∧ LargeConductorBound θ A B := by
  rw [elliottHalberstamConjecture_iff_psi]
  constructor
  · intro h θ _ hθ A hA
    exact ⟨1, one_pos, (ehLevelPsi_iff_largeConductor hθ zero_le_one).mp (h θ hθ) A hA⟩
  · intro h θ hθ
    by_cases hhalf : θ < 1 / 2
    · exact bombieriVinogradovPsi θ hhalf
    let t := (θ + 1) / 2
    have ht : t < 1 := by unfold t; linarith
    have ht' : 1 / 2 < t := by unfold t; linarith
    refine EHLevelPsi.mono (by unfold t; linarith : θ ≤ t) ?_
    rw [ehLevelPsi_iff_primitiveCancellation ht]
    intro A hA
    obtain ⟨B, hB, hlarge⟩ := h t ht' ht A hA
    exact (primitiveBound_iff_largeConductorBound ht hA hB.le).mpr hlarge
