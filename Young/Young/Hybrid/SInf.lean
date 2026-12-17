/-
Copyright 2026 Rasmus Rahbek Østergaard and contributors. Licensed under the Apache License 2.0.
-/
import Young.Hybrid.BilCalc

/-!
# The quadratic form as a bilinear form (Theorem 1.5, stage E2)

`bilForm_tsum`: the bilinear form of `K = Σ'_d K_d` is `Σ'_d` of the bilinear forms.
`wsum_eq_bilForm`: `Σ'_c w(c) |Σ_j ∫ β_j Λ_j(·, c)|² = bilForm J J (Σ'_c w(c) \bar Λ Λ) β β` for
summable weights `w ≥ 0` and `|Λ| ≤ 1`. With `Λ = λ_{χθ,t}` and `w = w(mn/N)` this is the dual
quadratic form `S_∞` with the pair kernel.
-/

open Finset MeasureTheory
open scoped ComplexConjugate

namespace Young.Hybrid

variable {ι ι₁ ι₂ : Type*} {J₁ : Finset ι₁} {J₂ : Finset ι₂}

theorem bilForm_tsum {α : Type*} [Countable α] (Kd : α → ι₁ → ℝ → ι₂ → ℝ → ℂ)
    {K : ι₁ → ℝ → ι₂ → ℝ → ℂ} (hK : ∀ j₁ t₁ j₂ t₂, K j₁ t₁ j₂ t₂ = ∑' d, Kd d j₁ t₁ j₂ t₂)
    (hc : ∀ d, KCont (Kd d)) {G : α → ℝ} (hG : Summable G)
    (hb : ∀ d j₁ t₁ j₂ t₂, ‖Kd d j₁ t₁ j₂ t₂‖ ≤ G d) {β₁ : ι₁ → ℝ → ℂ} {β₂ : ι₂ → ℝ → ℂ}
    (h₁ : BetaOK β₁) (h₂ : BetaOK β₂) :
    bilForm J₁ J₂ K β₁ β₂ = ∑' d, bilForm J₁ J₂ (Kd d) β₁ β₂ := by
  set I₁ : ι₁ → ℝ := fun j ↦ ∫ t, ‖β₁ j t‖
  set I₂ : ι₂ → ℝ := fun j ↦ ∫ t, ‖β₂ j t‖
  have nin : ∀ d j₁ j₂ t₁, ‖∫ t₂, conj (β₁ j₁ t₁) * β₂ j₂ t₂ * Kd d j₁ t₁ j₂ t₂‖ ≤
      ‖β₁ j₁ t₁‖ * G d * I₂ j₂ := by
    intro d j₁ j₂ t₁
    have hi : Integrable fun t₂ ↦ ‖β₁ j₁ t₁‖ * G d * ‖β₂ j₂ t₂‖ :=
      (h₂.integrable j₂).norm.const_mul _
    refine (norm_integral_le_of_norm_le hi (Filter.Eventually.of_forall fun t₂ ↦ ?_)).trans ?_
    · rw [norm_mul, norm_mul, Complex.norm_conj]
      have := hb d j₁ t₁ j₂ t₂
      calc ‖β₁ j₁ t₁‖ * ‖β₂ j₂ t₂‖ * ‖Kd d j₁ t₁ j₂ t₂‖ ≤ ‖β₁ j₁ t₁‖ * ‖β₂ j₂ t₂‖ * G d := by
            gcongr
        _ = _ := by ring
    · rw [integral_const_mul]
  have nout : ∀ d j₁ j₂, ‖∫ t₁, ∫ t₂, conj (β₁ j₁ t₁) * β₂ j₂ t₂ * Kd d j₁ t₁ j₂ t₂‖ ≤
      G d * (I₁ j₁ * I₂ j₂) := by
    intro d j₁ j₂
    have hi : Integrable fun t₁ ↦ ‖β₁ j₁ t₁‖ * G d * I₂ j₂ :=
      ((h₁.integrable j₁).norm.mul_const _).mul_const _
    refine (norm_integral_le_of_norm_le hi (Filter.Eventually.of_forall fun t₁ ↦ nin d j₁ j₂ t₁)).trans
      (le_of_eq ?_)
    rw [integral_mul_const, integral_mul_const]; ring
  have e : bilForm J₁ J₂ K β₁ β₂ = ∑' d, bilForm J₁ J₂ (Kd d) β₁ β₂ := by
    unfold bilForm
    have step : ∀ j₁ j₂, ∫ t₁, ∫ t₂, conj (β₁ j₁ t₁) * β₂ j₂ t₂ * K j₁ t₁ j₂ t₂ =
        ∑' d, ∫ t₁, ∫ t₂, conj (β₁ j₁ t₁) * β₂ j₂ t₂ * Kd d j₁ t₁ j₂ t₂ := by
      intro j₁ j₂
      have inner : ∀ t₁, ∫ t₂, conj (β₁ j₁ t₁) * β₂ j₂ t₂ * K j₁ t₁ j₂ t₂ =
          ∑' d, ∫ t₂, conj (β₁ j₁ t₁) * β₂ j₂ t₂ * Kd d j₁ t₁ j₂ t₂ := by
        intro t₁
        rw [integral_tsum_of_summable_integral_norm]
        · refine integral_congr_ae (Filter.Eventually.of_forall fun t₂ ↦ ?_)
          simp only [hK]; rw [tsum_mul_left]
        · exact fun d ↦ integrable_pair h₁ h₂ j₁ j₂ t₁
            ((hc d j₁ j₂).comp (continuous_const.prodMk continuous_id))
        · refine Summable.of_nonneg_of_le (fun d ↦ integral_nonneg fun _ ↦ norm_nonneg _)
            (fun d ↦ ?_) ((hG.mul_left ‖β₁ j₁ t₁‖).mul_right (I₂ j₂))
          refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _)
            ((h₂.integrable j₂).norm.const_mul (‖β₁ j₁ t₁‖ * G d))
            (Filter.Eventually.of_forall fun t₂ ↦ ?_) |>.trans (le_of_eq ?_)
          · simp only [norm_mul, Complex.norm_conj]
            have := hb d j₁ t₁ j₂ t₂
            calc ‖β₁ j₁ t₁‖ * ‖β₂ j₂ t₂‖ * ‖Kd d j₁ t₁ j₂ t₂‖ ≤ ‖β₁ j₁ t₁‖ * ‖β₂ j₂ t₂‖ * G d := by
                  gcongr
              _ = _ := by ring
          · rw [integral_const_mul]
      simp_rw [inner]
      rw [integral_tsum_of_summable_integral_norm]
      · exact fun d ↦ integrable_outer_pair h₁ h₂ (hc d) j₁ j₂
      · refine Summable.of_nonneg_of_le (fun d ↦ integral_nonneg fun _ ↦ norm_nonneg _)
          (fun d ↦ ?_) ((hG.mul_left (I₁ j₁)).mul_right (I₂ j₂))
        refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _)
          (((h₁.integrable j₁).norm.mul_const (G d)).mul_const (I₂ j₂))
          (Filter.Eventually.of_forall fun t₁ ↦ nin d j₁ j₂ t₁) |>.trans (le_of_eq ?_)
        rw [integral_mul_const, integral_mul_const]
    simp_rw [step]
    have hsum : ∀ j₁ j₂, Summable fun d ↦
        ∫ t₁, ∫ t₂, conj (β₁ j₁ t₁) * β₂ j₂ t₂ * Kd d j₁ t₁ j₂ t₂ := fun j₁ j₂ ↦
      Summable.of_norm_bounded (hG.mul_right (I₁ j₁ * I₂ j₂)) fun d ↦ nout d j₁ j₂
    rw [sum_congr rfl fun j₁ _ ↦ (Summable.tsum_finsetSum fun j₂ _ ↦ hsum j₁ j₂).symm]
    exact (Summable.tsum_finsetSum fun j₁ _ ↦ summable_sum fun j₂ _ ↦ hsum j₁ j₂).symm
  exact e

/-- **The weighted quadratic form of the side sums as a bilinear form.** -/
theorem wsum_eq_bilForm {κ : Type*} [Countable κ] (J : Finset ι) (Λ : ι → ℝ → κ → ℂ)
    (hΛ : ∀ j c, Continuous fun t ↦ Λ j t c) (hΛ1 : ∀ j t c, ‖Λ j t c‖ ≤ 1) (w : κ → ℝ)
    (hw : ∀ c, 0 ≤ w c) (hws : Summable w) {β : ι → ℝ → ℂ} (hβ : BetaOK β) :
    ((∑' c, w c * ‖sideSum J β Λ c‖ ^ 2 : ℝ) : ℂ) =
      bilForm J J (fun j₁ t₁ j₂ t₂ ↦ ∑' c, (w c : ℂ) * (conj (Λ j₁ t₁ c) * Λ j₂ t₂ c)) β β := by
  classical
  rw [bilForm_tsum (fun c j₁ t₁ j₂ t₂ ↦ (w c : ℂ) * (conj (Λ j₁ t₁ c) * Λ j₂ t₂ c))
    (fun _ _ _ _ ↦ rfl) (fun c j₁ j₂ ↦ ?_) hws (fun c j₁ t₁ j₂ t₂ ↦ ?_) hβ hβ]
  · rw [Complex.ofReal_tsum]
    refine tsum_congr fun c ↦ ?_
    have := bilForm_base (J₁ := J) (J₂ := J) {c} (fun c ↦ (w c : ℂ)) hΛ hΛ hβ hβ
    simp only [sum_singleton] at this
    rw [this, ← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq]
    push_cast; ring
  · exact continuous_const.mul ((Complex.continuous_conj.comp
      ((hΛ j₁ c).comp continuous_fst)).mul ((hΛ j₂ c).comp continuous_snd))
  · rw [norm_mul, norm_mul, Complex.norm_conj, Complex.norm_real, Real.norm_of_nonneg (hw c)]
    exact mul_le_of_le_one_right (hw c)
      (mul_le_one₀ (hΛ1 _ _ _) (norm_nonneg _) (hΛ1 _ _ _))

end Young.Hybrid
