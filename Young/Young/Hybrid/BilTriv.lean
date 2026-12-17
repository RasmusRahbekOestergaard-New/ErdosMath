/-
Copyright 2026 Rasmus Rahbek Østergaard and contributors. Licensed under the Apache License 2.0.
-/
import Young.Hybrid.BilBlocks

/-!
# The trivial bilinear bound (Theorem 1.5, stage E2)

A bounded kernel `|K| ≤ κ` vanishing for `|t₁ - t₂| > 2T'` satisfies
`BilBound (9 κ 2T' √(|J₁| |J₂|))` (`bilBound_trivial`): on blocks of length `2T'`,
`∫ |β| ≤ √(2T') ‖β‖₂` by Cauchy–Schwarz.
-/

open Finset MeasureTheory
open scoped ComplexConjugate

namespace Young.Hybrid

variable {ι ι₁ ι₂ : Type*}

/-- `∫ |f| ≤ √(b - a) ‖f‖₂` for `f` supported in `[a, b]`. -/
theorem integral_norm_le_sqrt {f : ℝ → ℂ} (hf : Continuous f) (hcs : HasCompactSupport f)
    {a b : ℝ} (hab : a ≤ b) (hsupp : ∀ t, t ∉ Set.Icc a b → f t = 0) :
    ∫ t, ‖f t‖ ≤ Real.sqrt (b - a) * Real.sqrt (∫ t, ‖f t‖ ^ 2) := by
  set μ := volume.restrict (Set.Icc a b)
  have e1 : ∫ t, ‖f t‖ = ∫ t, ‖f t‖ * 1 ∂μ := by
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero fun t ht ↦ by
      rw [hsupp t ht, norm_zero, zero_mul]]
    simp
  have e2 : ∫ t, ‖f t‖ ^ (2 : ℝ) ∂μ = ∫ t, ‖f t‖ ^ 2 := by
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero fun t ht ↦ by
      rw [hsupp t ht, norm_zero, Real.zero_rpow two_ne_zero]]
    simp only [Real.rpow_two]
  have e3 : ∫ _t, (1 : ℝ) ^ (2 : ℝ) ∂μ = b - a := by
    simp [μ, Real.volume_Icc, hab]
  have hn : Continuous fun t ↦ ‖f t‖ := hf.norm
  have hncs : HasCompactSupport fun t ↦ ‖f t‖ := hcs.norm
  have h := integral_mul_le_Lp_mul_Lq_of_nonneg (μ := μ) (p := 2) (q := 2) Real.HolderConjugate.two_two
    (f := fun t ↦ ‖f t‖) (g := fun _ ↦ (1 : ℝ)) (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _)
    (Filter.Eventually.of_forall fun _ ↦ zero_le_one) (hn.memLp_of_hasCompactSupport hncs)
    (memLp_const 1)
  rw [e2, e3, ← e1] at h
  rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, mul_comm]
  exact h

theorem BetaIn.integral_norm_le {β : ι → ℝ → ℂ} {T' : ℝ} (hT : 0 < T') {m : ℤ}
    (h : BetaIn (blk T' m) β) (j : ι) :
    ∫ t, ‖β j t‖ ≤ Real.sqrt (2 * T') * Real.sqrt (∫ t, ‖β j t‖ ^ 2) := by
  have := integral_norm_le_sqrt (h.1 j).1 (h.1 j).2 (a := (m - 1) * T') (b := (m + 1) * T')
    (by nlinarith) (fun t ht ↦ h.2 j t ht)
  rwa [show (m + 1 : ℝ) * T' - (m - 1) * T' = 2 * T' by ring] at this

theorem sum_sqrt_le (J : Finset ι) (I : ι → ℝ) (hI : ∀ j, 0 ≤ I j) :
    ∑ j ∈ J, Real.sqrt (I j) ≤ Real.sqrt (J.card) * Real.sqrt (∑ j ∈ J, I j) := by
  have := Real.sum_mul_le_sqrt_mul_sqrt J (fun j ↦ Real.sqrt (I j)) (fun _ ↦ (1 : ℝ))
  simp only [mul_one, one_pow, sum_const, nsmul_eq_mul, mul_one] at this
  simp only [Real.sq_sqrt (hI _)] at this
  rw [mul_comm]
  exact this

variable {J₁ : Finset ι₁} {J₂ : Finset ι₂}

/-- **The trivial bound on a pair of blocks.** -/
theorem bilBound_norm_blk {K : ι₁ → ℝ → ι₂ → ℝ → ℂ} (hK : KCont K) {κ : ℝ} (hκ : 0 ≤ κ)
    (hb : ∀ j₁ t₁ j₂ t₂, ‖K j₁ t₁ j₂ t₂‖ ≤ κ) {T' : ℝ} (hT : 0 < T') (m₁ m₂ : ℤ) :
    BilBound J₁ J₂ (blk T' m₁) (blk T' m₂) K
      (κ * (2 * T') * Real.sqrt (J₁.card * J₂.card)) := by
  intro β₁ β₂ h₁' h₂'
  have h₁ := h₁'.1
  have h₂ := h₂'.1
  set a : ι₁ → ℝ := fun j ↦ ∫ t, ‖β₁ j t‖
  set c : ι₂ → ℝ := fun j ↦ ∫ t, ‖β₂ j t‖
  have hterm : ∀ j₁ j₂, ‖∫ t₁, ∫ t₂, conj (β₁ j₁ t₁) * β₂ j₂ t₂ * K j₁ t₁ j₂ t₂‖ ≤
      κ * (a j₁ * c j₂) := by
    intro j₁ j₂
    have hin : ∀ t₁, ‖∫ t₂, conj (β₁ j₁ t₁) * β₂ j₂ t₂ * K j₁ t₁ j₂ t₂‖ ≤ ‖β₁ j₁ t₁‖ * (κ * c j₂) := by
      intro t₁
      refine (norm_integral_le_of_norm_le (g := fun t₂ ↦ ‖β₁ j₁ t₁‖ * κ * ‖β₂ j₂ t₂‖)
        ((h₂.integrable j₂).norm.const_mul _) (Filter.Eventually.of_forall fun t₂ ↦ ?_)).trans
        (le_of_eq ?_)
      · rw [norm_mul, norm_mul, Complex.norm_conj]
        have := hb j₁ t₁ j₂ t₂
        calc ‖β₁ j₁ t₁‖ * ‖β₂ j₂ t₂‖ * ‖K j₁ t₁ j₂ t₂‖ ≤ ‖β₁ j₁ t₁‖ * ‖β₂ j₂ t₂‖ * κ := by gcongr
          _ = _ := by ring
      · rw [integral_const_mul]; ring
    refine (norm_integral_le_of_norm_le ((h₁.integrable j₁).norm.mul_const _)
      (Filter.Eventually.of_forall hin)).trans (le_of_eq ?_)
    rw [integral_mul_const]; ring
  have ha : ∀ j, a j ≤ Real.sqrt (2 * T') * Real.sqrt (∫ t, ‖β₁ j t‖ ^ 2) :=
    fun j ↦ h₁'.integral_norm_le hT j
  have hc : ∀ j, c j ≤ Real.sqrt (2 * T') * Real.sqrt (∫ t, ‖β₂ j t‖ ^ 2) :=
    fun j ↦ h₂'.integral_norm_le hT j
  have ha0 : ∀ j, 0 ≤ a j := fun j ↦ integral_nonneg fun _ ↦ norm_nonneg _
  have hc0 : ∀ j, 0 ≤ c j := fun j ↦ integral_nonneg fun _ ↦ norm_nonneg _
  have hI₁ : ∀ j, 0 ≤ ∫ t, ‖β₁ j t‖ ^ 2 := fun j ↦ integral_nonneg fun _ ↦ by positivity
  have hI₂ : ∀ j, 0 ≤ ∫ t, ‖β₂ j t‖ ^ 2 := fun j ↦ integral_nonneg fun _ ↦ by positivity
  have hsa : ∑ j ∈ J₁, a j ≤ Real.sqrt (2 * T') * (Real.sqrt J₁.card * bnrm J₁ β₁) := by
    calc ∑ j ∈ J₁, a j ≤ ∑ j ∈ J₁, Real.sqrt (2 * T') * Real.sqrt (∫ t, ‖β₁ j t‖ ^ 2) :=
          sum_le_sum fun j _ ↦ ha j
      _ = Real.sqrt (2 * T') * ∑ j ∈ J₁, Real.sqrt (∫ t, ‖β₁ j t‖ ^ 2) := by rw [mul_sum]
      _ ≤ _ := mul_le_mul_of_nonneg_left (sum_sqrt_le J₁ _ hI₁) (Real.sqrt_nonneg _)
  have hsc : ∑ j ∈ J₂, c j ≤ Real.sqrt (2 * T') * (Real.sqrt J₂.card * bnrm J₂ β₂) := by
    calc ∑ j ∈ J₂, c j ≤ ∑ j ∈ J₂, Real.sqrt (2 * T') * Real.sqrt (∫ t, ‖β₂ j t‖ ^ 2) :=
          sum_le_sum fun j _ ↦ hc j
      _ = Real.sqrt (2 * T') * ∑ j ∈ J₂, Real.sqrt (∫ t, ‖β₂ j t‖ ^ 2) := by rw [mul_sum]
      _ ≤ _ := mul_le_mul_of_nonneg_left (sum_sqrt_le J₂ _ hI₂) (Real.sqrt_nonneg _)
  unfold bilForm
  calc ‖∑ j₁ ∈ J₁, ∑ j₂ ∈ J₂, ∫ t₁, ∫ t₂, conj (β₁ j₁ t₁) * β₂ j₂ t₂ * K j₁ t₁ j₂ t₂‖
      ≤ ∑ j₁ ∈ J₁, ∑ j₂ ∈ J₂, κ * (a j₁ * c j₂) :=
        (norm_sum_le _ _).trans (sum_le_sum fun j₁ _ ↦ (norm_sum_le _ _).trans
          (sum_le_sum fun j₂ _ ↦ hterm j₁ j₂))
    _ = κ * ((∑ j ∈ J₁, a j) * ∑ j ∈ J₂, c j) := by
        rw [sum_mul_sum, mul_sum]; simp only [mul_sum]
    _ ≤ κ * ((Real.sqrt (2 * T') * (Real.sqrt J₁.card * bnrm J₁ β₁)) *
          (Real.sqrt (2 * T') * (Real.sqrt J₂.card * bnrm J₂ β₂))) := by
        have := bnrm_nonneg J₁ β₁
        gcongr
    _ = κ * (Real.sqrt (2 * T') * Real.sqrt (2 * T')) * (Real.sqrt J₁.card * Real.sqrt J₂.card) *
          bnrm J₁ β₁ * bnrm J₂ β₂ := by ring
    _ = _ := by
        rw [Real.mul_self_sqrt (by positivity), ← Real.sqrt_mul (by positivity)]

/-- **The trivial bilinear bound** for a bounded kernel supported near the diagonal. -/
theorem bilBound_trivial {K : ι₁ → ℝ → ι₂ → ℝ → ℂ} (hK : KCont K) {κ : ℝ} (hκ : 0 ≤ κ)
    (hb : ∀ j₁ t₁ j₂ t₂, ‖K j₁ t₁ j₂ t₂‖ ≤ κ) {T' : ℝ} (hT : 0 < T')
    (hvan : ∀ j₁ t₁ j₂ t₂, 2 * T' < |t₁ - t₂| → K j₁ t₁ j₂ t₂ = 0) (S₁ S₂ : Set ℝ) :
    BilBound J₁ J₂ S₁ S₂ K (9 * (κ * (2 * T') * Real.sqrt (J₁.card * J₂.card))) :=
  bilBound_of_blocks hK hT hvan (by positivity)
    (fun m₁ m₂ _ ↦ bilBound_norm_blk hK hκ hb hT m₁ m₂) S₁ S₂

end Young.Hybrid
