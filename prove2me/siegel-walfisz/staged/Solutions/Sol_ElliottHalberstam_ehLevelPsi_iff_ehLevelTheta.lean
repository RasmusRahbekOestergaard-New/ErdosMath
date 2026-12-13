import Mathlib
import Definitions.Def_EH_Basic
import Definitions.Def_EH_ThetaForm
import Theorems.Thm_ElliottHalberstam_sum_abs_EPsi_sub_ETheta_isSmall

open Finset Real ArithmeticFunction
open ElliottHalberstam
open ElliottHalberstam in
theorem solution {θ : ℝ} (hθ : θ < 1) : EHLevelPsi θ ↔ EHLevelTheta θ := by
  constructor
  · intro h A hA
    obtain ⟨C₁, hC₁, h₁⟩ := h A hA
    obtain ⟨C₂, hC₂, h₂⟩ := sum_abs_EPsi_sub_ETheta_isSmall hθ hA
    refine ⟨C₁ + C₂, by positivity, fun x hx ↦ ?_⟩
    calc ∑ q ∈ Icc 1 ⌊x ^ θ⌋₊, ETheta x q
        ≤ ∑ q ∈ Icc 1 ⌊x ^ θ⌋₊, (EPsi x q + |EPsi x q - ETheta x q|) :=
          sum_le_sum fun q _ ↦ by linarith [neg_abs_le (EPsi x q - ETheta x q)]
      _ = ∑ q ∈ Icc 1 ⌊x ^ θ⌋₊, EPsi x q + ∑ q ∈ Icc 1 ⌊x ^ θ⌋₊, |EPsi x q - ETheta x q| :=
          sum_add_distrib
      _ ≤ C₁ * x / Real.log x ^ A + C₂ * x / Real.log x ^ A := add_le_add (h₁ x hx) (h₂ x hx)
      _ = (C₁ + C₂) * x / Real.log x ^ A := by ring
  · intro h A hA
    obtain ⟨C₁, hC₁, h₁⟩ := h A hA
    obtain ⟨C₂, hC₂, h₂⟩ := sum_abs_EPsi_sub_ETheta_isSmall hθ hA
    refine ⟨C₁ + C₂, by positivity, fun x hx ↦ ?_⟩
    calc ∑ q ∈ Icc 1 ⌊x ^ θ⌋₊, EPsi x q
        ≤ ∑ q ∈ Icc 1 ⌊x ^ θ⌋₊, (ETheta x q + |EPsi x q - ETheta x q|) :=
          sum_le_sum fun q _ ↦ by linarith [le_abs_self (EPsi x q - ETheta x q)]
      _ = ∑ q ∈ Icc 1 ⌊x ^ θ⌋₊, ETheta x q + ∑ q ∈ Icc 1 ⌊x ^ θ⌋₊, |EPsi x q - ETheta x q| :=
          sum_add_distrib
      _ ≤ C₁ * x / Real.log x ^ A + C₂ * x / Real.log x ^ A := add_le_add (h₁ x hx) (h₂ x hx)
      _ = (C₁ + C₂) * x / Real.log x ^ A := by ring
