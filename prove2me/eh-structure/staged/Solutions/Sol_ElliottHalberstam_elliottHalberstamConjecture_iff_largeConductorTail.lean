import Mathlib
import Definitions.Def_EH_LargeConductor
import Theorems.Thm_ElliottHalberstam_elliottHalberstamConjecture_iff_largeConductor
import Theorems.Thm_ElliottHalberstam_largeConductorBound_iff_tail

open Finset
open scoped Classical
open ElliottHalberstam
theorem solution {σ : ℝ} (hσ : σ < 1 / 2) :
    ElliottHalberstamConjecture ↔
      ∀ θ : ℝ, 1 / 2 < θ → θ < 1 → ∀ A : ℝ, 0 < A →
        ∃ B : ℝ, 0 < B ∧ LargeConductorTail σ θ A B := by
  rw [elliottHalberstamConjecture_iff_largeConductor]
  constructor
  · intro h θ h₁ h₂ A hA
    obtain ⟨B, hB, hb⟩ := h θ h₁ h₂ A hA
    exact ⟨B, hB, (largeConductorBound_iff_tail hσ hA hB.le).mp hb⟩
  · intro h θ h₁ h₂ A hA
    obtain ⟨B, hB, hb⟩ := h θ h₁ h₂ A hA
    exact ⟨B, hB, (largeConductorBound_iff_tail hσ hA hB.le).mpr hb⟩
