/-
Copyright 2026 Rasmus Rahbek Østergaard and contributors. Licensed under the Apache License 2.0.
-/
import Mathlib

/-!
# A calculus of bilinear bounds (Theorem 1.5, stage E2)

For finite index sets `J₁, J₂` and a kernel `K(j₁, t₁, j₂, t₂)`, `BilBound J₁ J₂ S₁ S₂ K B` says
`|Σ_{j₁, j₂} ∫∫ \bar β₁(j₁, t₁) β₂(j₂, t₂) K(j₁, t₁, j₂, t₂)| ≤ B ‖β₁‖ ‖β₂‖` for all continuous,
compactly supported `β₁, β₂`. The error terms of the functional-equation side are built from a base
kernel `Σ_c f(c) \bar Λ₁ Λ₂` (bounded by the large sieve, `bilBound_base`) by multiplying with side
factors (`bilBound_side`), finite sums, sums over `d` (`bilBound_tsum`) and integrals
(`bilBound_integral`).
-/

open Finset MeasureTheory
open scoped ComplexConjugate

namespace Young.Hybrid

variable {ι ι₁ ι₂ : Type*}

/-- Admissible coefficients: continuous with compact support. -/
def BetaOK (β : ι → ℝ → ℂ) : Prop := ∀ j, Continuous (β j) ∧ HasCompactSupport (β j)

/-- Admissible coefficients supported in `S`. -/
def BetaIn (S : Set ℝ) (β : ι → ℝ → ℂ) : Prop := BetaOK β ∧ ∀ j t, t ∉ S → β j t = 0

/-- `‖β‖ = (Σ_j ∫ |β_j|²)^{1/2}`. -/
noncomputable def bnrm (J : Finset ι) (β : ι → ℝ → ℂ) : ℝ := Real.sqrt (∑ j ∈ J, ∫ t, ‖β j t‖ ^ 2)

theorem bnrm_nonneg (J : Finset ι) (β : ι → ℝ → ℂ) : 0 ≤ bnrm J β := Real.sqrt_nonneg _

theorem BetaOK.integrable {β : ι → ℝ → ℂ} (h : BetaOK β) (j : ι) : Integrable (β j) :=
  (h j).1.integrable_of_hasCompactSupport (h j).2

theorem BetaOK.integrable_sq {β : ι → ℝ → ℂ} (h : BetaOK β) (j : ι) :
    Integrable fun t ↦ ‖β j t‖ ^ 2 :=
  Continuous.integrable_of_hasCompactSupport (f := fun t ↦ ‖β j t‖ ^ 2) ((h j).1.norm.pow 2)
    ((h j).2.norm.comp_left (g := fun x : ℝ ↦ x ^ 2) (by norm_num))

theorem BetaOK.mul {β ρ : ι → ℝ → ℂ} (h : BetaOK β) (hρ : ∀ j, Continuous (ρ j)) :
    BetaOK fun j t ↦ β j t * ρ j t :=
  fun j ↦ ⟨(h j).1.mul (hρ j), (h j).2.mul_right⟩

theorem sum_integral_sq_nonneg (J : Finset ι) (β : ι → ℝ → ℂ) :
    0 ≤ ∑ j ∈ J, ∫ t, ‖β j t‖ ^ 2 :=
  sum_nonneg fun _ _ ↦ integral_nonneg fun _ ↦ by positivity

theorem bnrm_sq (J : Finset ι) (β : ι → ℝ → ℂ) : bnrm J β ^ 2 = ∑ j ∈ J, ∫ t, ‖β j t‖ ^ 2 :=
  Real.sq_sqrt (sum_integral_sq_nonneg J β)

theorem bnrm_mul_le {J : Finset ι} {β ρ : ι → ℝ → ℂ} (h : BetaOK β) {R : ℝ} (hR : 0 ≤ R)
    (hρ : ∀ j t, ‖ρ j t‖ ≤ R) : bnrm J (fun j t ↦ β j t * ρ j t) ≤ R * bnrm J β := by
  unfold bnrm
  rw [← Real.sqrt_sq hR, ← Real.sqrt_mul (sq_nonneg R)]
  refine Real.sqrt_le_sqrt ?_
  rw [mul_sum]
  refine sum_le_sum fun j _ ↦ ?_
  rw [← integral_const_mul]
  have hm : ∀ t, ‖β j t * ρ j t‖ ^ 2 ≤ R ^ 2 * ‖β j t‖ ^ 2 := fun t ↦ by
    rw [norm_mul, mul_pow, mul_comm]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (hρ j t) 2) (by positivity)
  by_cases hi : Integrable fun t ↦ ‖β j t * ρ j t‖ ^ 2
  · exact integral_mono hi ((h.integrable_sq j).const_mul _) hm
  · rw [integral_undef hi]
    exact integral_nonneg fun t ↦ by positivity

/-- The bilinear form `Σ_{j₁, j₂} ∫∫ \bar β₁ β₂ K`. -/
noncomputable def bilForm (J₁ : Finset ι₁) (J₂ : Finset ι₂) (K : ι₁ → ℝ → ι₂ → ℝ → ℂ)
    (β₁ : ι₁ → ℝ → ℂ) (β₂ : ι₂ → ℝ → ℂ) : ℂ :=
  ∑ j₁ ∈ J₁, ∑ j₂ ∈ J₂, ∫ t₁, ∫ t₂, conj (β₁ j₁ t₁) * β₂ j₂ t₂ * K j₁ t₁ j₂ t₂

/-- **Bilinear bound.** -/
def BilBound (J₁ : Finset ι₁) (J₂ : Finset ι₂) (S₁ S₂ : Set ℝ) (K : ι₁ → ℝ → ι₂ → ℝ → ℂ)
    (B : ℝ) : Prop :=
  ∀ β₁ β₂, BetaIn S₁ β₁ → BetaIn S₂ β₂ → ‖bilForm J₁ J₂ K β₁ β₂‖ ≤ B * bnrm J₁ β₁ * bnrm J₂ β₂

variable {J₁ : Finset ι₁} {J₂ : Finset ι₂} {S₁ S₂ : Set ℝ}

theorem BilBound.mono {K : ι₁ → ℝ → ι₂ → ℝ → ℂ} {B B' : ℝ} (h : BilBound J₁ J₂ S₁ S₂ K B)
    (hB : B ≤ B') : BilBound J₁ J₂ S₁ S₂ K B' := fun β₁ β₂ h₁ h₂ ↦
  (h β₁ β₂ h₁ h₂).trans (by
    gcongr
    · exact bnrm_nonneg _ _
    · exact (bnrm_nonneg _ _))

theorem BilBound.congr {K K' : ι₁ → ℝ → ι₂ → ℝ → ℂ} {B : ℝ} (h : BilBound J₁ J₂ S₁ S₂ K B)
    (hK : ∀ j₁ t₁ j₂ t₂, K j₁ t₁ j₂ t₂ = K' j₁ t₁ j₂ t₂) : BilBound J₁ J₂ S₁ S₂ K' B := by
  intro β₁ β₂ h₁ h₂
  have e : bilForm J₁ J₂ K' β₁ β₂ = bilForm J₁ J₂ K β₁ β₂ := by simp only [bilForm, hK]
  rw [e]; exact h β₁ β₂ h₁ h₂

theorem hasCompactSupport_prod_mul {f g : ℝ → ℂ} (hf : HasCompactSupport f)
    (hg : HasCompactSupport g) : HasCompactSupport fun p : ℝ × ℝ ↦ f p.1 * g p.2 := by
  refine HasCompactSupport.intro (hf.isCompact.prod hg.isCompact) fun p hp ↦ ?_
  rw [Set.mem_prod, not_and_or] at hp
  rcases hp with h | h
  · rw [image_eq_zero_of_notMem_tsupport h, zero_mul]
  · rw [image_eq_zero_of_notMem_tsupport h, mul_zero]

theorem integrable_pair {β₁ : ι₁ → ℝ → ℂ} {β₂ : ι₂ → ℝ → ℂ} (h₁ : BetaOK β₁) (h₂ : BetaOK β₂)
    {K : ι₁ → ℝ → ι₂ → ℝ → ℂ} (j₁ : ι₁) (j₂ : ι₂) (t₁ : ℝ)
    (hK : Continuous fun t₂ ↦ K j₁ t₁ j₂ t₂) :
    Integrable fun t₂ ↦ conj (β₁ j₁ t₁) * β₂ j₂ t₂ * K j₁ t₁ j₂ t₂ := by
  have hc : Continuous fun t₂ ↦ conj (β₁ j₁ t₁) * β₂ j₂ t₂ * K j₁ t₁ j₂ t₂ :=
    (continuous_const.mul (h₂ j₂).1).mul hK
  refine hc.integrable_of_hasCompactSupport ?_
  exact (h₂ j₂).2.mono fun t ht h0 ↦ ht (by simp only [h0, mul_zero, zero_mul])

theorem bilForm_add (K K' : ι₁ → ℝ → ι₂ → ℝ → ℂ) {β₁ : ι₁ → ℝ → ℂ} {β₂ : ι₂ → ℝ → ℂ}
    (h₁ : BetaOK β₁) (h₂ : BetaOK β₂)
    (hK : ∀ j₁ j₂, Continuous fun p : ℝ × ℝ ↦ K j₁ p.1 j₂ p.2)
    (hK' : ∀ j₁ j₂, Continuous fun p : ℝ × ℝ ↦ K' j₁ p.1 j₂ p.2) :
    bilForm J₁ J₂ (fun j₁ t₁ j₂ t₂ ↦ K j₁ t₁ j₂ t₂ + K' j₁ t₁ j₂ t₂) β₁ β₂ =
      bilForm J₁ J₂ K β₁ β₂ + bilForm J₁ J₂ K' β₁ β₂ := by
  unfold bilForm
  rw [← sum_add_distrib]
  refine sum_congr rfl fun j₁ _ ↦ ?_
  rw [← sum_add_distrib]
  refine sum_congr rfl fun j₂ _ ↦ ?_
  have ci : ∀ (L : ι₁ → ℝ → ι₂ → ℝ → ℂ), (∀ j₁ j₂, Continuous fun p : ℝ × ℝ ↦ L j₁ p.1 j₂ p.2) →
      ∀ t₁, Continuous fun t₂ ↦ L j₁ t₁ j₂ t₂ := fun L hL t₁ ↦
    (hL j₁ j₂).comp (continuous_const.prodMk continuous_id)
  have co : ∀ (L : ι₁ → ℝ → ι₂ → ℝ → ℂ), (∀ j₁ j₂, Continuous fun p : ℝ × ℝ ↦ L j₁ p.1 j₂ p.2) →
      Integrable fun t₁ ↦ ∫ t₂, conj (β₁ j₁ t₁) * β₂ j₂ t₂ * L j₁ t₁ j₂ t₂ := by
    intro L hL
    have hcont : Continuous fun p : ℝ × ℝ ↦ conj (β₁ j₁ p.1) * β₂ j₂ p.2 * L j₁ p.1 j₂ p.2 :=
      ((Complex.continuous_conj.comp ((h₁ j₁).1.comp continuous_fst)).mul
        ((h₂ j₂).1.comp continuous_snd)).mul (hL j₁ j₂)
    have hsupp : HasCompactSupport fun p : ℝ × ℝ ↦
        conj (β₁ j₁ p.1) * β₂ j₂ p.2 * L j₁ p.1 j₂ p.2 := by
      have hs : HasCompactSupport fun p : ℝ × ℝ ↦ conj (β₁ j₁ p.1) * β₂ j₂ p.2 := by
        exact hasCompactSupport_prod_mul ((h₁ j₁).2.comp_left (g := conj) (map_zero _)) (h₂ j₂).2
      exact hs.mul_right
    have hint : Integrable (fun p : ℝ × ℝ ↦ conj (β₁ j₁ p.1) * β₂ j₂ p.2 * L j₁ p.1 j₂ p.2)
        (volume.prod volume) := hcont.integrable_of_hasCompactSupport hsupp
    exact hint.integral_prod_left
  rw [← integral_add (co K hK) (co K' hK')]
  refine integral_congr_ae (Filter.Eventually.of_forall fun t₁ ↦ ?_)
  simp only
  rw [← integral_add (integrable_pair h₁ h₂ j₁ j₂ t₁ (ci K hK t₁))
    (integrable_pair h₁ h₂ j₁ j₂ t₁ (ci K' hK' t₁))]
  exact integral_congr_ae (Filter.Eventually.of_forall fun t₂ ↦ by simp only; ring)

/-- Joint continuity of a kernel in `(t₁, t₂)`. -/
def KCont (K : ι₁ → ℝ → ι₂ → ℝ → ℂ) : Prop :=
  ∀ j₁ j₂, Continuous fun p : ℝ × ℝ ↦ K j₁ p.1 j₂ p.2

theorem bilBound_add {K K' : ι₁ → ℝ → ι₂ → ℝ → ℂ} {B B' : ℝ} (hK : KCont K) (hK' : KCont K')
    (h : BilBound J₁ J₂ S₁ S₂ K B) (h' : BilBound J₁ J₂ S₁ S₂ K' B') :
    BilBound J₁ J₂ S₁ S₂ (fun j₁ t₁ j₂ t₂ ↦ K j₁ t₁ j₂ t₂ + K' j₁ t₁ j₂ t₂) (B + B') := by
  intro β₁ β₂ h₁' h₂'
  have h₁ := h₁'.1
  have h₂ := h₂'.1
  rw [bilForm_add K K' h₁ h₂ hK hK']
  refine (norm_add_le _ _).trans ?_
  have := h β₁ β₂ h₁' h₂'
  have := h' β₁ β₂ h₁' h₂'
  nlinarith

theorem KCont.add {K K' : ι₁ → ℝ → ι₂ → ℝ → ℂ} (hK : KCont K) (hK' : KCont K') :
    KCont fun j₁ t₁ j₂ t₂ ↦ K j₁ t₁ j₂ t₂ + K' j₁ t₁ j₂ t₂ :=
  fun j₁ j₂ ↦ (hK j₁ j₂).add (hK' j₁ j₂)

theorem KCont.sum {α : Type*} (s : Finset α) {K : α → ι₁ → ℝ → ι₂ → ℝ → ℂ}
    (hK : ∀ a ∈ s, KCont (K a)) : KCont fun j₁ t₁ j₂ t₂ ↦ ∑ a ∈ s, K a j₁ t₁ j₂ t₂ :=
  fun j₁ j₂ ↦ continuous_finsetSum _ fun a ha ↦ hK a ha j₁ j₂

theorem bilBound_zero : BilBound J₁ J₂ S₁ S₂ (fun _ _ _ _ ↦ (0 : ℂ)) 0 := by
  intro β₁ β₂ _ _
  simp [bilForm]

theorem bilBound_sum {α : Type*} (s : Finset α) {K : α → ι₁ → ℝ → ι₂ → ℝ → ℂ} {B : α → ℝ}
    (hK : ∀ a ∈ s, KCont (K a)) (h : ∀ a ∈ s, BilBound J₁ J₂ S₁ S₂ (K a) (B a)) :
    BilBound J₁ J₂ S₁ S₂ (fun j₁ t₁ j₂ t₂ ↦ ∑ a ∈ s, K a j₁ t₁ j₂ t₂) (∑ a ∈ s, B a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using bilBound_zero
  | insert a s ha ih =>
    simp only [sum_insert ha]
    exact bilBound_add (hK a (mem_insert_self a s)) (KCont.sum s fun b hb ↦ hK b (mem_insert_of_mem hb))
      (h a (mem_insert_self a s)) (ih (fun b hb ↦ hK b (mem_insert_of_mem hb))
        fun b hb ↦ h b (mem_insert_of_mem hb))

theorem bilBound_smul {K : ι₁ → ℝ → ι₂ → ℝ → ℂ} {B : ℝ} (z : ℂ) (h : BilBound J₁ J₂ S₁ S₂ K B) :
    BilBound J₁ J₂ S₁ S₂ (fun j₁ t₁ j₂ t₂ ↦ z * K j₁ t₁ j₂ t₂) (‖z‖ * B) := by
  intro β₁ β₂ h₁' h₂'
  have h₁ := h₁'.1
  have h₂ := h₂'.1
  have e : bilForm J₁ J₂ (fun j₁ t₁ j₂ t₂ ↦ z * K j₁ t₁ j₂ t₂) β₁ β₂ = z * bilForm J₁ J₂ K β₁ β₂ := by
    unfold bilForm
    rw [mul_sum]
    refine sum_congr rfl fun j₁ _ ↦ ?_
    rw [mul_sum]
    refine sum_congr rfl fun j₂ _ ↦ ?_
    rw [← integral_const_mul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun t₁ ↦ ?_)
    simp only
    rw [← integral_const_mul]
    exact integral_congr_ae (Filter.Eventually.of_forall fun t₂ ↦ by simp only; ring)
  rw [e, norm_mul, mul_assoc, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg z)
  have := h β₁ β₂ h₁' h₂'
  linarith

/-- **Side factors**: `\bar ρ₁(j₁, t₁) ρ₂(j₂, t₂) K` with `|ρᵢ| ≤ Rᵢ`. -/
theorem bilBound_side {K : ι₁ → ℝ → ι₂ → ℝ → ℂ} {B : ℝ} (h : BilBound J₁ J₂ S₁ S₂ K B) (hB : 0 ≤ B)
    {ρ₁ : ι₁ → ℝ → ℂ} {ρ₂ : ι₂ → ℝ → ℂ} (hc₁ : ∀ j, Continuous (ρ₁ j))
    (hc₂ : ∀ j, Continuous (ρ₂ j)) {R₁ R₂ : ℝ} (hR₁ : 0 ≤ R₁) (hR₂ : 0 ≤ R₂)
    (hρ₁ : ∀ j t, ‖ρ₁ j t‖ ≤ R₁) (hρ₂ : ∀ j t, ‖ρ₂ j t‖ ≤ R₂) {T₁ T₂ : Set ℝ}
    (hS₁ : ∀ j t, t ∉ S₁ → t ∈ T₁ → ρ₁ j t = 0) (hS₂ : ∀ j t, t ∉ S₂ → t ∈ T₂ → ρ₂ j t = 0) :
    BilBound J₁ J₂ T₁ T₂ (fun j₁ t₁ j₂ t₂ ↦ conj (ρ₁ j₁ t₁) * ρ₂ j₂ t₂ * K j₁ t₁ j₂ t₂)
      (R₁ * R₂ * B) := by
  intro β₁ β₂ h₁' h₂'
  have h₁ := h₁'.1
  have h₂ := h₂'.1
  have e : bilForm J₁ J₂ (fun j₁ t₁ j₂ t₂ ↦ conj (ρ₁ j₁ t₁) * ρ₂ j₂ t₂ * K j₁ t₁ j₂ t₂) β₁ β₂ =
      bilForm J₁ J₂ K (fun j t ↦ β₁ j t * ρ₁ j t) (fun j t ↦ β₂ j t * ρ₂ j t) := by
    unfold bilForm
    refine sum_congr rfl fun j₁ _ ↦ sum_congr rfl fun j₂ _ ↦ ?_
    refine integral_congr_ae (Filter.Eventually.of_forall fun t₁ ↦ ?_)
    refine integral_congr_ae (Filter.Eventually.of_forall fun t₂ ↦ ?_)
    simp only [map_mul]; ring
  rw [e]
  have m₁ : BetaIn S₁ fun j t ↦ β₁ j t * ρ₁ j t := ⟨h₁.mul hc₁, fun j t ht ↦ by
    show β₁ j t * ρ₁ j t = 0
    by_cases hT : t ∈ T₁
    · rw [hS₁ j t ht hT, mul_zero]
    · rw [h₁'.2 j t hT, zero_mul]⟩
  have m₂ : BetaIn S₂ fun j t ↦ β₂ j t * ρ₂ j t := ⟨h₂.mul hc₂, fun j t ht ↦ by
    show β₂ j t * ρ₂ j t = 0
    by_cases hT : t ∈ T₂
    · rw [hS₂ j t ht hT, mul_zero]
    · rw [h₂'.2 j t hT, zero_mul]⟩
  refine (h _ _ m₁ m₂).trans ?_
  have n₁ := bnrm_mul_le (J := J₁) h₁ hR₁ hρ₁
  have n₂ := bnrm_mul_le (J := J₂) h₂ hR₂ hρ₂
  have p₁ := bnrm_nonneg J₁ (fun j t ↦ β₁ j t * ρ₁ j t)
  have p₂ := bnrm_nonneg J₂ (fun j t ↦ β₂ j t * ρ₂ j t)
  calc B * bnrm J₁ (fun j t ↦ β₁ j t * ρ₁ j t) * bnrm J₂ (fun j t ↦ β₂ j t * ρ₂ j t)
      ≤ B * (R₁ * bnrm J₁ β₁) * (R₂ * bnrm J₂ β₂) :=
        mul_le_mul (mul_le_mul_of_nonneg_left n₁ hB) n₂ p₂
          (mul_nonneg hB (mul_nonneg hR₁ (bnrm_nonneg _ _)))
    _ = _ := by ring

/-- The side sums `A(c) = Σ_j ∫ β_j(t) Λ_j(t, c) dt`. -/
noncomputable def sideSum {κ : Type*} (J : Finset ι) (β : ι → ℝ → ℂ) (Λ : ι → ℝ → κ → ℂ)
    (c : κ) : ℂ :=
  ∑ j ∈ J, ∫ t, β j t * Λ j t c

/-- **The side large sieve**: `Σ_{c ∈ P} |Σ_j ∫ β_j Λ_j(·, c)|² ≤ D ‖β‖²`. -/
def SideSieve {κ : Type*} (J : Finset ι) (S : Set ℝ) (Λ : ι → ℝ → κ → ℂ) (P : Finset κ) (D : ℝ) :
    Prop :=
  ∀ β, BetaIn S β → ∑ c ∈ P, ‖sideSum J β Λ c‖ ^ 2 ≤ D * bnrm J β ^ 2

theorem bilForm_base {κ : Type*} (P : Finset κ) (f : κ → ℂ) {Λ₁ : ι₁ → ℝ → κ → ℂ}
    {Λ₂ : ι₂ → ℝ → κ → ℂ} (hΛ₁ : ∀ j c, Continuous fun t ↦ Λ₁ j t c)
    (hΛ₂ : ∀ j c, Continuous fun t ↦ Λ₂ j t c) {β₁ : ι₁ → ℝ → ℂ} {β₂ : ι₂ → ℝ → ℂ}
    (h₁ : BetaOK β₁) (h₂ : BetaOK β₂) :
    bilForm J₁ J₂ (fun j₁ t₁ j₂ t₂ ↦ ∑ c ∈ P, f c * (conj (Λ₁ j₁ t₁ c) * Λ₂ j₂ t₂ c)) β₁ β₂ =
      ∑ c ∈ P, f c * (conj (sideSum J₁ β₁ Λ₁ c) * sideSum J₂ β₂ Λ₂ c) := by
  have i₁ : ∀ j c, Integrable fun t ↦ β₁ j t * Λ₁ j t c := fun j c ↦
    ((h₁ j).1.mul (hΛ₁ j c)).integrable_of_hasCompactSupport (h₁ j).2.mul_right
  have i₂ : ∀ j c, Integrable fun t ↦ β₂ j t * Λ₂ j t c := fun j c ↦
    ((h₂ j).1.mul (hΛ₂ j c)).integrable_of_hasCompactSupport (h₂ j).2.mul_right
  have step : ∀ j₁ j₂, ∫ t₁, ∫ t₂, conj (β₁ j₁ t₁) * β₂ j₂ t₂ *
      ∑ c ∈ P, f c * (conj (Λ₁ j₁ t₁ c) * Λ₂ j₂ t₂ c) =
      ∑ c ∈ P, f c * (conj (∫ t, β₁ j₁ t * Λ₁ j₁ t c) * ∫ t, β₂ j₂ t * Λ₂ j₂ t c) := by
    intro j₁ j₂
    have inner : ∀ t₁, ∫ t₂, conj (β₁ j₁ t₁) * β₂ j₂ t₂ *
        ∑ c ∈ P, f c * (conj (Λ₁ j₁ t₁ c) * Λ₂ j₂ t₂ c) =
        ∑ c ∈ P, f c * conj (β₁ j₁ t₁ * Λ₁ j₁ t₁ c) * ∫ t, β₂ j₂ t * Λ₂ j₂ t c := by
      intro t₁
      calc _ = ∫ t₂, ∑ c ∈ P, f c * conj (β₁ j₁ t₁ * Λ₁ j₁ t₁ c) * (β₂ j₂ t₂ * Λ₂ j₂ t₂ c) :=
            integral_congr_ae (Filter.Eventually.of_forall fun t₂ ↦ by
              simp only [mul_sum, map_mul]
              exact sum_congr rfl fun c _ ↦ by ring)
        _ = _ := by
          rw [integral_finsetSum _ fun c _ ↦ (i₂ j₂ c).const_mul _]
          exact sum_congr rfl fun c _ ↦ integral_const_mul _ _
    simp_rw [inner]
    rw [integral_finsetSum _ fun c _ ↦ ?_]
    · refine sum_congr rfl fun c _ ↦ ?_
      rw [integral_mul_const, integral_const_mul, integral_conj]; ring
    · have hc : Continuous fun t ↦ conj (β₁ j₁ t * Λ₁ j₁ t c) :=
        Complex.continuous_conj.comp ((h₁ j₁).1.mul (hΛ₁ j₁ c))
      have hi : Integrable fun t ↦ conj (β₁ j₁ t * Λ₁ j₁ t c) :=
        hc.integrable_of_hasCompactSupport
          ((h₁ j₁).2.mono fun t ht h0 ↦ ht (by simp only [h0, zero_mul, map_zero]))
      exact (hi.const_mul (f c)).mul_const _
  unfold bilForm sideSum
  simp_rw [step]
  have e : ∀ c ∈ P, f c * (conj (∑ j ∈ J₁, ∫ t, β₁ j t * Λ₁ j t c) *
      ∑ j ∈ J₂, ∫ t, β₂ j t * Λ₂ j t c) = ∑ j₁ ∈ J₁, ∑ j₂ ∈ J₂,
        f c * (conj (∫ t, β₁ j₁ t * Λ₁ j₁ t c) * ∫ t, β₂ j₂ t * Λ₂ j₂ t c) := by
    intro c _
    rw [map_sum, sum_mul, mul_sum]
    refine sum_congr rfl fun j₁ _ ↦ ?_
    rw [mul_sum, mul_sum]
  rw [sum_congr rfl e]
  exact (sum_comm.trans (sum_congr rfl fun j₁ _ ↦ sum_comm)).symm

/-- **The base bound** (large sieve on both sides and Cauchy–Schwarz). -/
theorem bilBound_base {κ : Type*} (P : Finset κ) (f : κ → ℂ) {F : ℝ} (hF0 : 0 ≤ F)
    (hF : ∀ c ∈ P, ‖f c‖ ≤ F)
    {Λ₁ : ι₁ → ℝ → κ → ℂ} {Λ₂ : ι₂ → ℝ → κ → ℂ} (hΛ₁ : ∀ j c, Continuous fun t ↦ Λ₁ j t c)
    (hΛ₂ : ∀ j c, Continuous fun t ↦ Λ₂ j t c) {D₁ D₂ : ℝ} (s₁ : SideSieve J₁ S₁ Λ₁ P D₁)
    (s₂ : SideSieve J₂ S₂ Λ₂ P D₂) :
    BilBound J₁ J₂ S₁ S₂ (fun j₁ t₁ j₂ t₂ ↦ ∑ c ∈ P, f c * (conj (Λ₁ j₁ t₁ c) * Λ₂ j₂ t₂ c))
      (F * Real.sqrt D₁ * Real.sqrt D₂) := by
  intro β₁ β₂ h₁' h₂'
  have h₁ := h₁'.1
  have h₂ := h₂'.1
  rw [bilForm_base P f hΛ₁ hΛ₂ h₁ h₂]
  set A₁ := sideSum J₁ β₁ Λ₁
  set A₂ := sideSum J₂ β₂ Λ₂
  calc ‖∑ c ∈ P, f c * (conj (A₁ c) * A₂ c)‖ ≤ ∑ c ∈ P, F * (‖A₁ c‖ * ‖A₂ c‖) := by
        refine (norm_sum_le _ _).trans (sum_le_sum fun c hc ↦ ?_)
        rw [norm_mul, norm_mul, Complex.norm_conj]
        exact mul_le_mul_of_nonneg_right (hF c hc) (by positivity)
    _ = F * ∑ c ∈ P, ‖A₁ c‖ * ‖A₂ c‖ := by rw [mul_sum]
    _ ≤ F * (Real.sqrt (∑ c ∈ P, ‖A₁ c‖ ^ 2) * Real.sqrt (∑ c ∈ P, ‖A₂ c‖ ^ 2)) :=
        mul_le_mul_of_nonneg_left (Real.sum_mul_le_sqrt_mul_sqrt _ _ _) hF0
    _ ≤ F * (Real.sqrt (D₁ * bnrm J₁ β₁ ^ 2) * Real.sqrt (D₂ * bnrm J₂ β₂ ^ 2)) := by
        gcongr
        · exact s₁ β₁ h₁'
        · exact s₂ β₂ h₂'
    _ = _ := by
        rw [Real.sqrt_mul' _ (sq_nonneg _), Real.sqrt_mul' _ (sq_nonneg _),
          Real.sqrt_sq (bnrm_nonneg _ _), Real.sqrt_sq (bnrm_nonneg _ _)]
        ring

theorem integrable_norm_pair {β₁ : ι₁ → ℝ → ℂ} {β₂ : ι₂ → ℝ → ℂ} (h₁ : BetaOK β₁) (h₂ : BetaOK β₂)
    (j₁ : ι₁) (j₂ : ι₂) :
    Integrable (fun t : ℝ × ℝ ↦ ‖β₁ j₁ t.1‖ * ‖β₂ j₂ t.2‖) (volume.prod volume) :=
  (h₁.integrable j₁).norm.mul_prod (h₂.integrable j₂).norm

/-- Fubini for one term of `bilForm` with a kernel given by an integral. -/
theorem integral_pair_swap {β₁ : ι₁ → ℝ → ℂ} {β₂ : ι₂ → ℝ → ℂ} (h₁ : BetaOK β₁) (h₂ : BetaOK β₂)
    (Ky : ℝ → ι₁ → ℝ → ι₂ → ℝ → ℂ) (j₁ : ι₁) (j₂ : ι₂)
    (hc : Continuous fun p : ℝ × ℝ × ℝ ↦ Ky p.1 j₁ p.2.1 j₂ p.2.2) {G : ℝ → ℝ}
    (hG : Integrable G) (hb : ∀ y t₁ t₂, ‖Ky y j₁ t₁ j₂ t₂‖ ≤ G y) :
    Integrable (fun p : ℝ × (ℝ × ℝ) ↦ conj (β₁ j₁ p.2.1) * β₂ j₂ p.2.2 * Ky p.1 j₁ p.2.1 j₂ p.2.2)
        (volume.prod (volume.prod volume)) ∧
      Integrable (fun y ↦ ∫ t₁, ∫ t₂, conj (β₁ j₁ t₁) * β₂ j₂ t₂ * Ky y j₁ t₁ j₂ t₂) ∧
      ∫ t₁, ∫ t₂, conj (β₁ j₁ t₁) * β₂ j₂ t₂ * ∫ y, Ky y j₁ t₁ j₂ t₂ =
        ∫ y, ∫ t₁, ∫ t₂, conj (β₁ j₁ t₁) * β₂ j₂ t₂ * Ky y j₁ t₁ j₂ t₂ := by
  set Φ : ℝ × (ℝ × ℝ) → ℂ := fun p ↦ conj (β₁ j₁ p.2.1) * β₂ j₂ p.2.2 * Ky p.1 j₁ p.2.1 j₂ p.2.2
  have hΦc : Continuous Φ := by
    refine ((Complex.continuous_conj.comp ((h₁ j₁).1.comp (continuous_fst.comp continuous_snd))).mul
      ((h₂ j₂).1.comp (continuous_snd.comp continuous_snd))).mul hc
  have hΦi : Integrable Φ (volume.prod (volume.prod volume)) := by
    refine Integrable.mono' (hG.mul_prod (integrable_norm_pair h₁ h₂ j₁ j₂))
      hΦc.aestronglyMeasurable (Filter.Eventually.of_forall fun p ↦ ?_)
    simp only [Φ, norm_mul, Complex.norm_conj]
    have := hb p.1 p.2.1 p.2.2
    have hg : 0 ≤ G p.1 := (norm_nonneg _).trans this
    calc ‖β₁ j₁ p.2.1‖ * ‖β₂ j₂ p.2.2‖ * ‖Ky p.1 j₁ p.2.1 j₂ p.2.2‖
        ≤ ‖β₁ j₁ p.2.1‖ * ‖β₂ j₂ p.2.2‖ * G p.1 := by gcongr
      _ = _ := by ring
  have hfix : ∀ y, Integrable (fun t : ℝ × ℝ ↦ Φ (y, t)) (volume.prod volume) := by
    intro y
    refine Integrable.mono' ((integrable_norm_pair h₁ h₂ j₁ j₂).mul_const (G y))
      (hΦc.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
      (Filter.Eventually.of_forall fun t ↦ ?_)
    simp only [Φ, norm_mul, Complex.norm_conj]
    gcongr
    exact hb y t.1 t.2
  refine ⟨hΦi, hΦi.integral_prod_left.congr (Filter.Eventually.of_forall fun y ↦ ?_), ?_⟩
  · exact integral_prod _ (hfix y)
  calc ∫ t₁, ∫ t₂, conj (β₁ j₁ t₁) * β₂ j₂ t₂ * ∫ y, Ky y j₁ t₁ j₂ t₂
      = ∫ t₁, ∫ t₂, ∫ y, Φ (y, (t₁, t₂)) := by
        refine integral_congr_ae (Filter.Eventually.of_forall fun t₁ ↦ ?_)
        refine integral_congr_ae (Filter.Eventually.of_forall fun t₂ ↦ ?_)
        simp only [Φ]
        rw [integral_const_mul]
    _ = ∫ t : ℝ × ℝ, ∫ y, Φ (y, t) ∂volume ∂(volume.prod volume) :=
        (integral_prod (fun t : ℝ × ℝ ↦ ∫ y, Φ (y, t)) hΦi.integral_prod_right).symm
    _ = ∫ y, ∫ t : ℝ × ℝ, Φ (y, t) ∂(volume.prod volume) :=
        (integral_integral_swap (f := fun y t ↦ Φ (y, t)) hΦi).symm
    _ = _ := by
        refine integral_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_)
        exact integral_prod _ (hfix y)

/-- **Integral layer**: a kernel `K = ∫ K_y dy` with `BilBound (K_y) (B y)`. -/
theorem bilBound_integral (Ky : ℝ → ι₁ → ℝ → ι₂ → ℝ → ℂ) {K : ι₁ → ℝ → ι₂ → ℝ → ℂ}
    (hK : ∀ j₁ t₁ j₂ t₂, K j₁ t₁ j₂ t₂ = ∫ y, Ky y j₁ t₁ j₂ t₂)
    (hc : ∀ j₁ j₂, Continuous fun p : ℝ × ℝ × ℝ ↦ Ky p.1 j₁ p.2.1 j₂ p.2.2) {G : ℝ → ℝ}
    (hG : Integrable G) (hb : ∀ y j₁ t₁ j₂ t₂, ‖Ky y j₁ t₁ j₂ t₂‖ ≤ G y) {B : ℝ → ℝ}
    (hB : Integrable B) (h : ∀ y, BilBound J₁ J₂ S₁ S₂ (Ky y) (B y)) :
    BilBound J₁ J₂ S₁ S₂ K (∫ y, B y) := by
  intro β₁ β₂ h₁' h₂'
  have h₁ := h₁'.1
  have h₂ := h₂'.1
  have hs := fun j₁ j₂ ↦ integral_pair_swap h₁ h₂ Ky j₁ j₂ (hc j₁ j₂) hG (hb · j₁ · j₂ ·)
  have e : bilForm J₁ J₂ K β₁ β₂ = ∫ y, bilForm J₁ J₂ (Ky y) β₁ β₂ := by
    unfold bilForm
    simp_rw [hK]
    rw [integral_finsetSum _ fun j₁ _ ↦ integrable_finsetSum _ fun j₂ _ ↦ (hs j₁ j₂).2.1]
    refine sum_congr rfl fun j₁ _ ↦ ?_
    rw [integral_finsetSum _ fun j₂ _ ↦ (hs j₁ j₂).2.1]
    exact sum_congr rfl fun j₂ _ ↦ (hs j₁ j₂).2.2
  rw [e]
  have hn : ∀ y, ‖bilForm J₁ J₂ (Ky y) β₁ β₂‖ ≤ B y * (bnrm J₁ β₁ * bnrm J₂ β₂) := fun y ↦ by
    rw [← mul_assoc]; exact h y β₁ β₂ h₁' h₂'
  refine (norm_integral_le_of_norm_le (hB.mul_const _) (Filter.Eventually.of_forall hn)).trans ?_
  rw [integral_mul_const, mul_assoc]

/-- **Integral layer**, with the hypotheses only on `J₁ × J₂`. -/
theorem bilBound_integral' (Ky : ℝ → ι₁ → ℝ → ι₂ → ℝ → ℂ) {K : ι₁ → ℝ → ι₂ → ℝ → ℂ}
    (hK : ∀ j₁ ∈ J₁, ∀ t₁, ∀ j₂ ∈ J₂, ∀ t₂, K j₁ t₁ j₂ t₂ = ∫ y, Ky y j₁ t₁ j₂ t₂)
    (hc : ∀ j₁ ∈ J₁, ∀ j₂ ∈ J₂, Continuous fun p : ℝ × ℝ × ℝ ↦ Ky p.1 j₁ p.2.1 j₂ p.2.2)
    {G : ℝ → ℝ} (hG : Integrable G)
    (hb : ∀ y, ∀ j₁ ∈ J₁, ∀ t₁, ∀ j₂ ∈ J₂, ∀ t₂, ‖Ky y j₁ t₁ j₂ t₂‖ ≤ G y) {B : ℝ → ℝ}
    (hB : Integrable B) (h : ∀ y, BilBound J₁ J₂ S₁ S₂ (Ky y) (B y)) :
    BilBound J₁ J₂ S₁ S₂ K (∫ y, B y) := by
  intro β₁ β₂ h₁' h₂'
  have h₁ := h₁'.1
  have h₂ := h₂'.1
  have hs : ∀ j₁ ∈ J₁, ∀ j₂ ∈ J₂, _ := fun j₁ hj₁ j₂ hj₂ ↦
    integral_pair_swap h₁ h₂ Ky j₁ j₂ (hc j₁ hj₁ j₂ hj₂) hG (fun y t₁ t₂ ↦ hb y j₁ hj₁ t₁ j₂ hj₂ t₂)
  have e : bilForm J₁ J₂ K β₁ β₂ = ∫ y, bilForm J₁ J₂ (Ky y) β₁ β₂ := by
    unfold bilForm
    rw [integral_finsetSum _ fun j₁ hj₁ ↦ integrable_finsetSum _ fun j₂ hj₂ ↦
      (hs j₁ hj₁ j₂ hj₂).2.1]
    refine sum_congr rfl fun j₁ hj₁ ↦ ?_
    rw [integral_finsetSum _ fun j₂ hj₂ ↦ (hs j₁ hj₁ j₂ hj₂).2.1]
    refine sum_congr rfl fun j₂ hj₂ ↦ ?_
    rw [← (hs j₁ hj₁ j₂ hj₂).2.2]
    refine integral_congr_ae (Filter.Eventually.of_forall fun t₁ ↦ ?_)
    refine integral_congr_ae (Filter.Eventually.of_forall fun t₂ ↦ ?_)
    simp only [hK j₁ hj₁ t₁ j₂ hj₂ t₂]
  rw [e]
  have hn : ∀ y, ‖bilForm J₁ J₂ (Ky y) β₁ β₂‖ ≤ B y * (bnrm J₁ β₁ * bnrm J₂ β₂) := fun y ↦ by
    rw [← mul_assoc]; exact h y β₁ β₂ h₁' h₂'
  refine (norm_integral_le_of_norm_le (hB.mul_const _) (Filter.Eventually.of_forall hn)).trans ?_
  rw [integral_mul_const, mul_assoc]

theorem integrable_outer_pair {β₁ : ι₁ → ℝ → ℂ} {β₂ : ι₂ → ℝ → ℂ} (h₁ : BetaOK β₁) (h₂ : BetaOK β₂)
    {L : ι₁ → ℝ → ι₂ → ℝ → ℂ} (hL : KCont L) (j₁ : ι₁) (j₂ : ι₂) :
    Integrable fun t₁ ↦ ∫ t₂, conj (β₁ j₁ t₁) * β₂ j₂ t₂ * L j₁ t₁ j₂ t₂ := by
  have hcont : Continuous fun p : ℝ × ℝ ↦ conj (β₁ j₁ p.1) * β₂ j₂ p.2 * L j₁ p.1 j₂ p.2 :=
    ((Complex.continuous_conj.comp ((h₁ j₁).1.comp continuous_fst)).mul
      ((h₂ j₂).1.comp continuous_snd)).mul (hL j₁ j₂)
  have hsupp : HasCompactSupport fun p : ℝ × ℝ ↦
      conj (β₁ j₁ p.1) * β₂ j₂ p.2 * L j₁ p.1 j₂ p.2 :=
    (hasCompactSupport_prod_mul ((h₁ j₁).2.comp_left (g := conj) (map_zero _)) (h₂ j₂).2).mul_right
  have hint : Integrable (fun p : ℝ × ℝ ↦ conj (β₁ j₁ p.1) * β₂ j₂ p.2 * L j₁ p.1 j₂ p.2)
      (volume.prod volume) := hcont.integrable_of_hasCompactSupport hsupp
  exact hint.integral_prod_left

/-- **Sum layer**: a kernel `K = Σ'_d K_d` with `BilBound (K_d) (B d)`. -/
theorem bilBound_tsum {α : Type*} [Countable α] (Kd : α → ι₁ → ℝ → ι₂ → ℝ → ℂ)
    {K : ι₁ → ℝ → ι₂ → ℝ → ℂ} (hK : ∀ j₁ t₁ j₂ t₂, K j₁ t₁ j₂ t₂ = ∑' d, Kd d j₁ t₁ j₂ t₂)
    (hc : ∀ d, KCont (Kd d)) {G : α → ℝ} (hG : Summable G)
    (hb : ∀ d j₁ t₁ j₂ t₂, ‖Kd d j₁ t₁ j₂ t₂‖ ≤ G d) {B : α → ℝ} (hB : Summable B)
    (h : ∀ d, BilBound J₁ J₂ S₁ S₂ (Kd d) (B d)) : BilBound J₁ J₂ S₁ S₂ K (∑' d, B d) := by
  intro β₁ β₂ h₁' h₂'
  have h₁ := h₁'.1
  have h₂ := h₂'.1
  set I₁ : ι₁ → ℝ := fun j ↦ ∫ t, ‖β₁ j t‖
  set I₂ : ι₂ → ℝ := fun j ↦ ∫ t, ‖β₂ j t‖
  have hI₁ : ∀ j, 0 ≤ I₁ j := fun j ↦ integral_nonneg fun _ ↦ norm_nonneg _
  have hI₂ : ∀ j, 0 ≤ I₂ j := fun j ↦ integral_nonneg fun _ ↦ norm_nonneg _
  -- the inner integrals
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
  rw [e]
  have := tsum_of_norm_bounded (hB.mul_right (bnrm J₁ β₁ * bnrm J₂ β₂)).hasSum fun d ↦ by
    rw [← mul_assoc]; exact h d β₁ β₂ h₁' h₂'
  rw [tsum_mul_right, ← mul_assoc] at this
  exact this

end Young.Hybrid
