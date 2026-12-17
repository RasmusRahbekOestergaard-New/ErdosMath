/-
Copyright 2026 Rasmus Rahbek Østergaard and contributors. Licensed under the Apache License 2.0.
-/
import Young.Hybrid.PairDecomp

/-!
# Replacing the kernel on primitive configurations (Theorem 1.5, stage E2)

In `pairAvg H r'` the kernel `H(γψ₁, γψ₂)` is weighted by `Σ_u c_{r'}(u) ψ₁⁻¹(u) ψ₂(u)`, which is
`1[ψ₁⁻¹ψ₂ primitive]`. So `H` may be replaced by any `H'(γ, ψ₁, ψ₂)` that agrees with it when
`ψ₁⁻¹ψ₂` is primitive (`pairAvg_congr_prim`); the new expression still separates `ψ₁` from `ψ₂`.
-/

open Finset DirichletCharacter

namespace Young.Hybrid

variable {r : ℕ} [NeZero r]

open scoped Classical in
theorem sum_cPrim_pairs (X : DirichletCharacter ℂ r → DirichletCharacter ℂ r → ℂ) :
    ∑ u : (ZMod r)ˣ, cPrim r u * ∑ ψ₁ : DirichletCharacter ℂ r, ∑ ψ₂ : DirichletCharacter ℂ r,
        ψ₁⁻¹ u * ψ₂ u * X ψ₁ ψ₂ =
      ∑ ψ₁ : DirichletCharacter ℂ r, ∑ ψ₂ : DirichletCharacter ℂ r,
        if (ψ₁⁻¹ * ψ₂).IsPrimitive then X ψ₁ ψ₂ else 0 := by
  simp_rw [mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun ψ₁ _ ↦ ?_
  rw [sum_comm]
  refine sum_congr rfl fun ψ₂ _ ↦ ?_
  have h := sum_cPrim_mul (ψ₁⁻¹ * ψ₂)
  simp only [MulChar.mul_apply] at h
  have e : (if (ψ₁⁻¹ * ψ₂).IsPrimitive then X ψ₁ ψ₂ else 0) =
      (if (ψ₁⁻¹ * ψ₂).IsPrimitive then 1 else 0) * X ψ₁ ψ₂ := by split_ifs <;> simp
  rw [e, ← h, sum_mul]
  exact sum_congr rfl fun u _ ↦ by ring

/-- The `r'`-average with a kernel of `(γ, ψ₁, ψ₂)`. -/
noncomputable def pairAvg' {R : ℕ} [NeZero R] (r' : ℕ) [NeZero r']
    (H' : DirichletCharacter ℂ R → DirichletCharacter ℂ r' → DirichletCharacter ℂ r' → ℂ) : ℂ :=
  (Fintype.card (DirichletCharacter ℂ r') : ℂ)⁻¹ *
    ∑ γ : DirichletCharacter ℂ R, ∑ u : (ZMod r')ˣ, cPrim r' u *
      ∑ ψ₁ : DirichletCharacter ℂ r', ∑ ψ₂ : DirichletCharacter ℂ r', ψ₁⁻¹ u * ψ₂ u * H' γ ψ₁ ψ₂

theorem pairAvg_eq_pairAvg' {R : ℕ} [NeZero R]
    (H : DirichletCharacter ℂ R → DirichletCharacter ℂ R → ℂ) {r' : ℕ} (hr : r' ∣ R) :
    haveI := neZero_of_dvd hr
    pairAvg H r' hr = pairAvg' r' (fun γ ψ₁ ψ₂ ↦ H (γ * changeLevel hr ψ₁) (γ * changeLevel hr ψ₂)) :=
  rfl

/-- **Changing the kernel on primitive configurations.** -/
theorem pairAvg'_congr_prim {R : ℕ} [NeZero R] {r' : ℕ} [NeZero r']
    {H₁ H₂ : DirichletCharacter ℂ R → DirichletCharacter ℂ r' → DirichletCharacter ℂ r' → ℂ}
    (h : ∀ γ ψ₁ ψ₂, (ψ₁⁻¹ * ψ₂).IsPrimitive → H₁ γ ψ₁ ψ₂ = H₂ γ ψ₁ ψ₂) :
    pairAvg' r' H₁ = pairAvg' r' H₂ := by
  classical
  unfold pairAvg'
  congr 1
  refine sum_congr rfl fun γ _ ↦ ?_
  rw [sum_cPrim_pairs (H₁ γ), sum_cPrim_pairs (H₂ γ)]
  refine sum_congr rfl fun ψ₁ _ ↦ sum_congr rfl fun ψ₂ _ ↦ ?_
  split_ifs with hp
  · exact h γ ψ₁ ψ₂ hp
  · rfl

theorem pairAvg'_add {R : ℕ} [NeZero R] {r' : ℕ} [NeZero r']
    (H₁ H₂ : DirichletCharacter ℂ R → DirichletCharacter ℂ r' → DirichletCharacter ℂ r' → ℂ) :
    pairAvg' r' (fun γ ψ₁ ψ₂ ↦ H₁ γ ψ₁ ψ₂ + H₂ γ ψ₁ ψ₂) = pairAvg' r' H₁ + pairAvg' r' H₂ := by
  unfold pairAvg'
  rw [← mul_add, ← sum_add_distrib]
  congr 1
  refine sum_congr rfl fun γ _ ↦ ?_
  rw [← sum_add_distrib]
  refine sum_congr rfl fun u _ ↦ ?_
  rw [← mul_add, ← sum_add_distrib]
  congr 1
  refine sum_congr rfl fun ψ₁ _ ↦ ?_
  rw [← sum_add_distrib]
  exact sum_congr rfl fun ψ₂ _ ↦ by ring

end Young.Hybrid
