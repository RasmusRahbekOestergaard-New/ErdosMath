/-
Copyright 2026 Rasmus Rahbek Østergaard and contributors. Licensed under the Apache License 2.0.
-/
import Young.Hybrid.CharPairs

/-!
# Bounding the conductor averages of Lemma 4.9 (Theorem 1.5, stage E2)

`pairAvg H r' = |G_{r'}|⁻¹ Σ_γ Σ_u c(u) Σ_{ψ₁, ψ₂} \bar ψ₁(u) ψ₂(u) H(γψ₁, γψ₂)`.
`norm_pairAvg_le`: if every twisted bilinear form `Σ_{ψ₁, ψ₂} \bar w₁(ψ₁) w₂(ψ₂) H(γψ₁, γψ₂)` with
`|wᵢ| ≤ 1` is at most `B (Σ_{ψ₁} n₁(γψ₁)²)^{1/2} (Σ_{ψ₂} n₂(γψ₂)²)^{1/2}`, then
`|pairAvg H r'| ≤ (Σ_u |c(u)|) B (Σ_ν n₁(ν)²)^{1/2} (Σ_ν n₂(ν)²)^{1/2}` (Cauchy–Schwarz over `γ`).
(`sum_norm_cPrim_le`: `Σ_u |c(u)| ≤ τ(r')`.)
-/

open Finset DirichletCharacter
open scoped ComplexConjugate

namespace Young.Hybrid

theorem sum_mulRight_changeLevel {R r' : ℕ} [NeZero R] [NeZero r'] (hr : r' ∣ R)
    (f : DirichletCharacter ℂ R → ℝ) :
    ∑ γ : DirichletCharacter ℂ R, ∑ ψ : DirichletCharacter ℂ r', f (γ * changeLevel hr ψ) =
      (Fintype.card (DirichletCharacter ℂ r') : ℝ) * ∑ ν, f ν := by
  rw [sum_comm]
  have : ∀ ψ : DirichletCharacter ℂ r', ∑ γ : DirichletCharacter ℂ R,
      f (γ * changeLevel hr ψ) = ∑ ν, f ν := fun ψ ↦
    Fintype.sum_equiv (Equiv.mulRight (changeLevel hr ψ)) _ _ fun γ ↦ rfl
  rw [sum_congr rfl fun ψ _ ↦ this ψ, sum_const, card_univ, nsmul_eq_mul]

theorem inv_apply_unit {r' : ℕ} (ψ : DirichletCharacter ℂ r') (u : (ZMod r')ˣ) :
    ψ⁻¹ (u : ZMod r') = conj (ψ u) := by
  rw [MulChar.inv_apply_eq_inv', Complex.inv_eq_conj (ψ.unit_norm_eq_one u)]

/-- **Bounding a conductor average.** -/
theorem norm_pairAvg_le {R : ℕ} [NeZero R]
    (H : DirichletCharacter ℂ R → DirichletCharacter ℂ R → ℂ) {r' : ℕ} (hr : r' ∣ R)
    (n₁ n₂ : DirichletCharacter ℂ R → ℝ) {B : ℝ} (hB : 0 ≤ B)
    (hH : haveI := neZero_of_dvd hr; ∀ (γ : DirichletCharacter ℂ R)
      (w₁ w₂ : DirichletCharacter ℂ r' → ℂ), (∀ ψ, ‖w₁ ψ‖ ≤ 1) → (∀ ψ, ‖w₂ ψ‖ ≤ 1) →
      ‖∑ ψ₁, ∑ ψ₂, conj (w₁ ψ₁) * w₂ ψ₂ * H (γ * changeLevel hr ψ₁) (γ * changeLevel hr ψ₂)‖ ≤
        B * Real.sqrt (∑ ψ, n₁ (γ * changeLevel hr ψ) ^ 2) *
          Real.sqrt (∑ ψ, n₂ (γ * changeLevel hr ψ) ^ 2)) :
    haveI := neZero_of_dvd hr
    ‖pairAvg H r' hr‖ ≤ (∑ u : (ZMod r')ˣ, ‖cPrim r' u‖) * B *
      Real.sqrt (∑ ν, n₁ ν ^ 2) * Real.sqrt (∑ ν, n₂ ν ^ 2) := by
  haveI := neZero_of_dvd hr
  set G : ℝ := (Fintype.card (DirichletCharacter ℂ r') : ℝ)
  have hG : 0 < G := by simp only [G]; exact_mod_cast Fintype.card_pos
  set a : DirichletCharacter ℂ R → ℝ := fun γ ↦ Real.sqrt (∑ ψ, n₁ (γ * changeLevel hr ψ) ^ 2)
  set b : DirichletCharacter ℂ R → ℝ := fun γ ↦ Real.sqrt (∑ ψ, n₂ (γ * changeLevel hr ψ) ^ 2)
  set Cu := ∑ u : (ZMod r')ˣ, ‖cPrim r' u‖
  have hCu : 0 ≤ Cu := sum_nonneg fun _ _ ↦ norm_nonneg _
  unfold pairAvg
  have step : ∀ γ u, ‖cPrim r' u * ∑ ψ₁ : DirichletCharacter ℂ r', ∑ ψ₂ : DirichletCharacter ℂ r',
      ψ₁⁻¹ (u : ZMod r') * ψ₂ u * H (γ * changeLevel hr ψ₁) (γ * changeLevel hr ψ₂)‖ ≤
      ‖cPrim r' u‖ * (B * a γ * b γ) := by
    intro γ u
    rw [norm_mul]
    refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
    have := hH γ (fun ψ ↦ ψ u) (fun ψ ↦ ψ u) (fun ψ ↦ (ψ.unit_norm_eq_one u).le)
      (fun ψ ↦ (ψ.unit_norm_eq_one u).le)
    simp only [inv_apply_unit] at this ⊢
    exact this
  calc ‖(G : ℂ)⁻¹ * ∑ γ : DirichletCharacter ℂ R, ∑ u : (ZMod r')ˣ, cPrim r' u *
        ∑ ψ₁ : DirichletCharacter ℂ r', ∑ ψ₂ : DirichletCharacter ℂ r',
          ψ₁⁻¹ (u : ZMod r') * ψ₂ u * H (γ * changeLevel hr ψ₁) (γ * changeLevel hr ψ₂)‖
      ≤ G⁻¹ * ∑ γ : DirichletCharacter ℂ R, ∑ u : (ZMod r')ˣ, ‖cPrim r' u‖ * (B * a γ * b γ) := by
        rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hG.le]
        refine mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans (sum_le_sum fun γ _ ↦
          (norm_sum_le _ _).trans (sum_le_sum fun u _ ↦ step γ u))) (by positivity)
    _ = G⁻¹ * (Cu * B) * ∑ γ, a γ * b γ := by
        have : ∀ γ, ∑ u : (ZMod r')ˣ, ‖cPrim r' u‖ * (B * a γ * b γ) = Cu * B * (a γ * b γ) :=
          fun γ ↦ by rw [← sum_mul]; ring
        rw [sum_congr rfl fun γ _ ↦ this γ, ← mul_sum]; ring
    _ ≤ G⁻¹ * (Cu * B) * (Real.sqrt (∑ γ, a γ ^ 2) * Real.sqrt (∑ γ, b γ ^ 2)) :=
        mul_le_mul_of_nonneg_left (Real.sum_mul_le_sqrt_mul_sqrt _ _ _) (by positivity)
    _ = _ := by
        have ea : ∑ γ, a γ ^ 2 = G * ∑ ν, n₁ ν ^ 2 := by
          simp only [a, Real.sq_sqrt (sum_nonneg fun _ _ ↦ sq_nonneg _)]
          exact sum_mulRight_changeLevel hr (fun ν ↦ n₁ ν ^ 2)
        have eb : ∑ γ, b γ ^ 2 = G * ∑ ν, n₂ ν ^ 2 := by
          simp only [b, Real.sq_sqrt (sum_nonneg fun _ _ ↦ sq_nonneg _)]
          exact sum_mulRight_changeLevel hr (fun ν ↦ n₂ ν ^ 2)
        rw [ea, eb, Real.sqrt_mul hG.le, Real.sqrt_mul hG.le]
        have : Real.sqrt G ^ 2 = G := Real.sq_sqrt hG.le
        field_simp
        rw [this]; ring

/-- The conductor average with the kernel in the variables `(γ, ψ₁, ψ₂)`. -/
noncomputable def pairAvgX {R r' : ℕ} [NeZero r']
    (H : DirichletCharacter ℂ R → DirichletCharacter ℂ r' → DirichletCharacter ℂ r' → ℂ) : ℂ :=
  (Fintype.card (DirichletCharacter ℂ r') : ℂ)⁻¹ *
    ∑ γ : DirichletCharacter ℂ R, ∑ u : (ZMod r')ˣ, cPrim r' u *
      ∑ ψ₁ : DirichletCharacter ℂ r', ∑ ψ₂ : DirichletCharacter ℂ r', ψ₁⁻¹ u * ψ₂ u * H γ ψ₁ ψ₂

theorem pairAvg_eq_X {R : ℕ} [NeZero R]
    (H : DirichletCharacter ℂ R → DirichletCharacter ℂ R → ℂ) {r' : ℕ} (hr : r' ∣ R) :
    haveI := neZero_of_dvd hr
    pairAvg H r' hr = pairAvgX fun γ ψ₁ ψ₂ ↦ H (γ * changeLevel hr ψ₁) (γ * changeLevel hr ψ₂) :=
  rfl

/-- Only the pairs with `ψ̄₁ψ₂` primitive count. -/
theorem pairAvgX_congr {R r' : ℕ} [NeZero r']
    {H H' : DirichletCharacter ℂ R → DirichletCharacter ℂ r' → DirichletCharacter ℂ r' → ℂ}
    (h : ∀ γ ψ₁ ψ₂, (ψ₁⁻¹ * ψ₂).IsPrimitive → H γ ψ₁ ψ₂ = H' γ ψ₁ ψ₂) :
    pairAvgX H = pairAvgX H' := by
  classical
  have key : ∀ (K : DirichletCharacter ℂ R → DirichletCharacter ℂ r' → DirichletCharacter ℂ r' → ℂ)
      (γ : DirichletCharacter ℂ R), ∑ u : (ZMod r')ˣ, cPrim r' u *
        ∑ ψ₁ : DirichletCharacter ℂ r', ∑ ψ₂ : DirichletCharacter ℂ r', ψ₁⁻¹ u * ψ₂ u * K γ ψ₁ ψ₂ =
      ∑ ψ₁ : DirichletCharacter ℂ r', ∑ ψ₂ : DirichletCharacter ℂ r',
        (if (ψ₁⁻¹ * ψ₂).IsPrimitive then 1 else 0) * K γ ψ₁ ψ₂ := by
    intro K γ
    simp only [mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun ψ₁ _ ↦ ?_
    rw [sum_comm]
    refine sum_congr rfl fun ψ₂ _ ↦ ?_
    rw [← sum_cPrim_mul, sum_mul]
    refine sum_congr rfl fun u _ ↦ ?_
    rw [MulChar.mul_apply]; ring
  unfold pairAvgX
  congr 1
  refine sum_congr rfl fun γ _ ↦ ?_
  rw [key, key]
  refine sum_congr rfl fun ψ₁ _ ↦ sum_congr rfl fun ψ₂ _ ↦ ?_
  split_ifs with hp
  · rw [h γ ψ₁ ψ₂ hp]
  · simp

/-- **Bounding a conductor average**, with the kernel written in the variables `(γ, ψ₁, ψ₂)`. -/
theorem norm_pairAvgX_le {R r' : ℕ} [NeZero R] [NeZero r'] (hr : r' ∣ R)
    (H : DirichletCharacter ℂ R → DirichletCharacter ℂ r' → DirichletCharacter ℂ r' → ℂ)
    (n₁ n₂ : DirichletCharacter ℂ R → ℝ) {B : ℝ} (hB : 0 ≤ B)
    (hH : ∀ (γ : DirichletCharacter ℂ R)
      (w₁ w₂ : DirichletCharacter ℂ r' → ℂ), (∀ ψ, ‖w₁ ψ‖ ≤ 1) → (∀ ψ, ‖w₂ ψ‖ ≤ 1) →
      ‖∑ ψ₁, ∑ ψ₂, conj (w₁ ψ₁) * w₂ ψ₂ * H γ ψ₁ ψ₂‖ ≤
        B * Real.sqrt (∑ ψ, n₁ (γ * changeLevel hr ψ) ^ 2) *
          Real.sqrt (∑ ψ, n₂ (γ * changeLevel hr ψ) ^ 2)) :
    ‖pairAvgX H‖ ≤ (∑ u : (ZMod r')ˣ, ‖cPrim r' u‖) * B *
      Real.sqrt (∑ ν, n₁ ν ^ 2) * Real.sqrt (∑ ν, n₂ ν ^ 2) := by
  set G : ℝ := (Fintype.card (DirichletCharacter ℂ r') : ℝ)
  have hG : 0 < G := by simp only [G]; exact_mod_cast Fintype.card_pos
  set a : DirichletCharacter ℂ R → ℝ := fun γ ↦ Real.sqrt (∑ ψ, n₁ (γ * changeLevel hr ψ) ^ 2)
  set b : DirichletCharacter ℂ R → ℝ := fun γ ↦ Real.sqrt (∑ ψ, n₂ (γ * changeLevel hr ψ) ^ 2)
  set Cu := ∑ u : (ZMod r')ˣ, ‖cPrim r' u‖
  have hCu : 0 ≤ Cu := sum_nonneg fun _ _ ↦ norm_nonneg _
  unfold pairAvgX
  have step : ∀ γ u, ‖cPrim r' u * ∑ ψ₁ : DirichletCharacter ℂ r', ∑ ψ₂ : DirichletCharacter ℂ r',
      ψ₁⁻¹ (u : ZMod r') * ψ₂ u * H γ ψ₁ ψ₂‖ ≤
      ‖cPrim r' u‖ * (B * a γ * b γ) := by
    intro γ u
    rw [norm_mul]
    refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
    have := hH γ (fun ψ ↦ ψ u) (fun ψ ↦ ψ u) (fun ψ ↦ (ψ.unit_norm_eq_one u).le)
      (fun ψ ↦ (ψ.unit_norm_eq_one u).le)
    simp only [inv_apply_unit] at this ⊢
    exact this
  calc ‖(G : ℂ)⁻¹ * ∑ γ : DirichletCharacter ℂ R, ∑ u : (ZMod r')ˣ, cPrim r' u *
        ∑ ψ₁ : DirichletCharacter ℂ r', ∑ ψ₂ : DirichletCharacter ℂ r',
          ψ₁⁻¹ (u : ZMod r') * ψ₂ u * H γ ψ₁ ψ₂‖
      ≤ G⁻¹ * ∑ γ : DirichletCharacter ℂ R, ∑ u : (ZMod r')ˣ, ‖cPrim r' u‖ * (B * a γ * b γ) := by
        rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hG.le]
        refine mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans (sum_le_sum fun γ _ ↦
          (norm_sum_le _ _).trans (sum_le_sum fun u _ ↦ step γ u))) (by positivity)
    _ = G⁻¹ * (Cu * B) * ∑ γ, a γ * b γ := by
        have : ∀ γ, ∑ u : (ZMod r')ˣ, ‖cPrim r' u‖ * (B * a γ * b γ) = Cu * B * (a γ * b γ) :=
          fun γ ↦ by rw [← sum_mul]; ring
        rw [sum_congr rfl fun γ _ ↦ this γ, ← mul_sum]; ring
    _ ≤ G⁻¹ * (Cu * B) * (Real.sqrt (∑ γ, a γ ^ 2) * Real.sqrt (∑ γ, b γ ^ 2)) :=
        mul_le_mul_of_nonneg_left (Real.sum_mul_le_sqrt_mul_sqrt _ _ _) (by positivity)
    _ = _ := by
        have ea : ∑ γ, a γ ^ 2 = G * ∑ ν, n₁ ν ^ 2 := by
          simp only [a, Real.sq_sqrt (sum_nonneg fun _ _ ↦ sq_nonneg _)]
          exact sum_mulRight_changeLevel hr (fun ν ↦ n₁ ν ^ 2)
        have eb : ∑ γ, b γ ^ 2 = G * ∑ ν, n₂ ν ^ 2 := by
          simp only [b, Real.sq_sqrt (sum_nonneg fun _ _ ↦ sq_nonneg _)]
          exact sum_mulRight_changeLevel hr (fun ν ↦ n₂ ν ^ 2)
        rw [ea, eb, Real.sqrt_mul hG.le, Real.sqrt_mul hG.le]
        have : Real.sqrt G ^ 2 = G := Real.sq_sqrt hG.le
        field_simp
        rw [this]; ring

end Young.Hybrid
