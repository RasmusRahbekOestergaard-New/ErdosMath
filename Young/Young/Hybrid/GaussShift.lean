/-
Copyright 2026 Rasmus Rahbek Østergaard and contributors. Licensed under the Apache License 2.0.
-/
import Young.Hybrid.GaussWeight
import Young.Hybrid.ContourShift

/-!
# Contour shifts against the Gaussian Mellin weight (Theorem 1.5, stages D and E)

`gauss_shift`: let `σ₀ < s₀ < σ₁` (with `s₀` real) and `Z = E/(s - s₀) + F` on an open set
containing the closed strip `σ₀ ≤ Re s ≤ σ₁`, with `E, F` holomorphic there and
`‖Z(s)‖ ≤ K (1 + |Im s|)^A` on the strip for `|Im s| ≥ 1`. Then
`∫ w̃(σ₁ + iy) X^{σ₁+iy} Z(σ₁ + iy) dy = 2π w̃(s₀) X^{s₀} E(s₀) + ∫ w̃(σ₀ + iy) X^{σ₀+iy} Z(σ₀ + iy) dy`.

Only polynomial growth of `Z` is needed, because `|w̃(σ + iy)| ≍ exp((σ² - y²)/4)`.
-/

open MeasureTheory Set Complex Filter Topology

namespace Young.Hybrid

open MeasureTheory Filter Set in
private theorem integrable_of_decay_g {g : ℝ → ℂ} (hg : Continuous g) {K : ℝ} {p : ℕ} (hp : 2 ≤ p)
    (h : ∀ y, ‖g y‖ * (1 + |y|) ^ p ≤ K) : Integrable g := by
  have hint : Integrable fun y : ℝ ↦ K * (1 + ‖y‖) ^ (-(p : ℝ)) := by
    refine (integrable_one_add_norm ?_).const_mul K
    simp only [Module.finrank_self, Nat.cast_one]
    exact_mod_cast (by omega : 1 < p)
  refine hint.mono' hg.aestronglyMeasurable (Eventually.of_forall fun y ↦ ?_)
  have hpos : 0 < (1 + |y|) ^ p := by positivity
  rw [Real.norm_eq_abs, Real.rpow_neg (by positivity), Real.rpow_natCast, ← div_eq_mul_inv,
    le_div_iff₀ hpos]
  exact h y

open MeasureTheory Filter Set in
private theorem integrable_of_decay_g' {g : ℝ → ℂ} (hg : Continuous g) {K : ℝ} {p : ℕ} (hp : 2 ≤ p)
    (h : ∀ y, 1 ≤ |y| → ‖g y‖ * (1 + |y|) ^ p ≤ K) : Integrable g := by
  obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Icc (-1 : ℝ) 1)
    (f := fun y ↦ ‖g y‖ * (1 + |y|) ^ p) (by fun_prop)
  refine integrable_of_decay_g hg (K := max K B) hp fun y ↦ ?_
  by_cases hy : 1 ≤ |y|
  · exact (h y hy).trans (le_max_left _ _)
  · push Not at hy
    have := hB y ⟨by linarith [neg_abs_le y], by linarith [le_abs_self y]⟩
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)] at this
    exact this.trans (le_max_right _ _)


/-- `e^{-y²/4} (1 + |y|)^n ≤ n! e²`. -/
theorem exp_neg_sq_mul_pow_le (n : ℕ) (y : ℝ) :
    Real.exp (-(y ^ 2) / 4) * (1 + |y|) ^ n ≤ n.factorial * Real.exp 2 := by
  have h1 : (1 + |y|) ^ n ≤ n.factorial * Real.exp (1 + |y|) := by
    have := Real.pow_div_factorial_le_exp (x := 1 + |y|) (by positivity) n
    rw [div_le_iff₀ (by exact_mod_cast Nat.factorial_pos n)] at this
    linarith
  have h2 : Real.exp (-(y ^ 2) / 4) * Real.exp (1 + |y|) ≤ Real.exp 2 := by
    rw [← Real.exp_add]
    refine Real.exp_le_exp.2 ?_
    have : |y| ^ 2 = y ^ 2 := sq_abs y
    nlinarith [sq_nonneg (|y| - 2)]
  calc Real.exp (-(y ^ 2) / 4) * (1 + |y|) ^ n
      ≤ Real.exp (-(y ^ 2) / 4) * (n.factorial * Real.exp (1 + |y|)) :=
        mul_le_mul_of_nonneg_left h1 (Real.exp_pos _).le
    _ = n.factorial * (Real.exp (-(y ^ 2) / 4) * Real.exp (1 + |y|)) := by ring
    _ ≤ n.factorial * Real.exp 2 :=
        mul_le_mul_of_nonneg_left h2 (by positivity)

/-- `|w̃(σ + iy)| (1 + |y|)^n ≤ C` uniformly for `|σ| ≤ B`. -/
theorem norm_gwM_mul_pow_le (n : ℕ) (B : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ σ y : ℝ, |σ| ≤ B → ‖gwM (σ + y * I)‖ * (1 + |y|) ^ n ≤ C := by
  refine ⟨gwC * Real.sqrt Real.pi * Real.exp (B ^ 2 / 4) * (n.factorial * Real.exp 2),
    by have := gwC_pos; positivity, fun σ y hσ ↦ ?_⟩
  rw [norm_gwM]
  have hσ2 : σ ^ 2 ≤ B ^ 2 := by
    have := sq_abs σ; nlinarith [abs_nonneg σ]
  have e : Real.exp ((σ ^ 2 - y ^ 2) / 4) = Real.exp (σ ^ 2 / 4) * Real.exp (-(y ^ 2) / 4) := by
    rw [← Real.exp_add]; congr 1; ring
  rw [e]
  have h1 : Real.exp (σ ^ 2 / 4) ≤ Real.exp (B ^ 2 / 4) := Real.exp_le_exp.2 (by linarith)
  have h2 := exp_neg_sq_mul_pow_le n y
  have hc : 0 ≤ gwC * Real.sqrt Real.pi := by have := gwC_pos; positivity
  calc gwC * Real.sqrt Real.pi * (Real.exp (σ ^ 2 / 4) * Real.exp (-(y ^ 2) / 4)) * (1 + |y|) ^ n
      = gwC * Real.sqrt Real.pi * Real.exp (σ ^ 2 / 4) *
          (Real.exp (-(y ^ 2) / 4) * (1 + |y|) ^ n) := by ring
    _ ≤ gwC * Real.sqrt Real.pi * Real.exp (B ^ 2 / 4) * (n.factorial * Real.exp 2) := by
        gcongr

/-- **Contour shift past a simple pole against the Gaussian weight.** -/
theorem gauss_shift {X σ₀ σ₁ s₀ : ℝ} (hX : 0 < X) (h0 : σ₀ < s₀) (h1 : s₀ < σ₁)
    {U : Set ℂ} (hU : IsOpen U) (hsub : {s : ℂ | σ₀ ≤ s.re ∧ s.re ≤ σ₁} ⊆ U)
    {Z E F : ℂ → ℂ} (hZ : ∀ s ∈ U, s ≠ s₀ → Z s = (s - s₀)⁻¹ * E s + F s)
    (hE : DifferentiableOn ℂ E U) (hF : DifferentiableOn ℂ F U)
    {K : ℝ} {A : ℕ}
    (hbound : ∀ s : ℂ, σ₀ ≤ s.re → s.re ≤ σ₁ → 1 ≤ |s.im| → ‖Z s‖ ≤ K * (1 + |s.im|) ^ A) :
    (∫ y : ℝ, gwM (σ₁ + y * I) * (X : ℂ) ^ (σ₁ + y * I) * Z (σ₁ + y * I)) =
      2 * Real.pi * (gwM s₀ * (X : ℂ) ^ (s₀ : ℂ) * E s₀) +
        ∫ y : ℝ, gwM (σ₀ + y * I) * (X : ℂ) ^ (σ₀ + y * I) * Z (σ₀ + y * I) := by
  have hX0 : (X : ℂ) ≠ 0 := by exact_mod_cast hX.ne'
  have hXd : Differentiable ℂ fun s : ℂ ↦ (X : ℂ) ^ s :=
    fun s ↦ differentiableAt_id.const_cpow (Or.inl hX0)
  have hgd : Differentiable ℂ gwM := by unfold gwM; fun_prop
  have hs₀U : (s₀ : ℂ) ∈ U := hsub ⟨by simp; linarith, by simp; linarith⟩
  set f : ℂ → ℂ := fun s ↦ gwM s * (X : ℂ) ^ s * Z s with hfdef
  set h : ℂ → ℂ := fun s ↦ gwM s * (X : ℂ) ^ s * E s with hhdef
  set G : ℂ → ℂ := fun s ↦ gwM s * (X : ℂ) ^ s * F s + dslope h s₀ s with hGdef
  set c : ℂ := h s₀ with hcdef
  have hhU : DifferentiableOn ℂ h U :=
    ((hgd.differentiableOn).mul hXd.differentiableOn).mul hE
  have hGU : DifferentiableOn ℂ G U :=
    (((hgd.differentiableOn).mul hXd.differentiableOn).mul hF).add
      ((differentiableOn_dslope (hU.mem_nhds hs₀U)).2 hhU)
  set f' : ℂ → ℂ := fun s ↦ G s + c / (s - s₀) with hf'def
  have hff' : ∀ s ∈ U, s ≠ s₀ → f' s = f s := by
    intro s hs hs1
    have hs1' : s - s₀ ≠ 0 := sub_ne_zero.2 hs1
    simp only [hf'def, hGdef, hfdef, dslope_of_ne _ hs1, slope_def_field, hZ s hs hs1, hcdef,
      hhdef]
    field_simp
    ring
  have hstrip : ∀ s : ℂ, σ₀ ≤ s.re → s.re ≤ σ₁ → s ∈ U := fun s a b ↦ hsub ⟨a, b⟩
  -- decay of `f` on the strip
  set B : ℝ := |σ₀| + |σ₁| with hB
  obtain ⟨Cg, hCg0, hCg⟩ := norm_gwM_mul_pow_le (A + 2) B
  set C : ℝ := Cg * (X ^ σ₀ + X ^ σ₁) * max K 0 with hCdef
  have hfbd : ∀ s : ℂ, σ₀ ≤ s.re → s.re ≤ σ₁ → 1 ≤ |s.im| → ‖f s‖ * (1 + |s.im|) ^ 2 ≤ C := by
    intro s ha hb hc
    have hsB : |s.re| ≤ B := by
      rw [hB]; rcases le_total 0 s.re with h | h
      · rw [abs_of_nonneg h]; have := le_abs_self σ₁; have := abs_nonneg σ₀; linarith
      · rw [abs_of_nonpos h]; have := neg_abs_le σ₀; have := abs_nonneg σ₁; linarith
    have hM := hCg s.re s.im hsB
    rw [show (s.re : ℂ) + s.im * I = s from re_add_im s] at hM
    have hZs : ‖Z s‖ ≤ max K 0 * (1 + |s.im|) ^ A :=
      (hbound s ha hb hc).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
    have hXs : ‖(X : ℂ) ^ s‖ ≤ X ^ σ₀ + X ^ σ₁ := by
      rw [norm_cpow_eq_rpow_re_of_pos hX]
      rcases le_total X 1 with hX1 | hX1
      · have := Real.rpow_le_rpow_of_exponent_ge hX hX1 ha
        linarith [Real.rpow_nonneg hX.le σ₁]
      · have := Real.rpow_le_rpow_of_exponent_le hX1 hb
        linarith [Real.rpow_nonneg hX.le σ₀]
    calc ‖f s‖ * (1 + |s.im|) ^ 2
        = ‖gwM s‖ * ‖(X : ℂ) ^ s‖ * ‖Z s‖ * (1 + |s.im|) ^ 2 := by
          simp only [hfdef, norm_mul]
      _ ≤ ‖gwM s‖ * (X ^ σ₀ + X ^ σ₁) * (max K 0 * (1 + |s.im|) ^ A) * (1 + |s.im|) ^ 2 := by
          gcongr
      _ = (‖gwM s‖ * (1 + |s.im|) ^ (A + 2)) * (X ^ σ₀ + X ^ σ₁) * max K 0 := by ring
      _ ≤ C := by rw [hCdef]; gcongr
  have hline : ∀ σ : ℝ, σ₀ ≤ σ → σ ≤ σ₁ → σ ≠ s₀ → Integrable fun y : ℝ ↦ f' (σ + y * I) := by
    intro σ ha hb hne
    have hpath : Continuous fun y : ℝ ↦ (σ : ℂ) + y * I := by fun_prop
    have hcont : Continuous fun y : ℝ ↦ f' (σ + y * I) := by
      refine (hGU.continuousOn.comp_continuous hpath fun y ↦ ?_).add
        (continuous_const.div (hpath.sub continuous_const) fun y hy ↦ ?_)
      · exact hstrip _ (by simp; linarith) (by simp; linarith)
      · have := congrArg Complex.re hy; simp at this; exact hne (by linarith)
    refine integrable_of_decay_g' hcont (K := C) (p := 2) le_rfl fun y hy ↦ ?_
    have hs : ((σ : ℂ) + y * I) ≠ s₀ := fun h ↦ by
      have := congrArg Complex.im h; simp at this; rw [this] at hy; simp at hy; linarith
    rw [hff' _ (hstrip _ (by simp; linarith) (by simp; linarith)) hs]
    simpa using hfbd (σ + y * I) (by simpa using ha) (by simpa using hb) (by simpa using hy)
  have hdec : ∀ δ > 0, ∃ T₀ : ℝ, ∀ T ≥ T₀, ∀ σ ∈ Icc σ₀ σ₁,
      ‖f' (σ + T * I)‖ ≤ δ ∧ ‖f' (σ + ((-T : ℝ) : ℂ) * I)‖ ≤ δ := by
    intro δ hδ
    refine ⟨max 1 (C / δ), fun T hT σ hσ ↦ ?_⟩
    have hT1 : 1 ≤ T := le_trans (le_max_left _ _) hT
    have hTC : C / δ ≤ T := le_trans (le_max_right _ _) hT
    have key : ∀ τ : ℝ, |τ| = T → ‖f' (σ + τ * I)‖ ≤ δ := by
      intro τ hτ
      have hs : ((σ : ℂ) + τ * I) ≠ s₀ := fun h ↦ by
        have := congrArg Complex.im h; simp at this; rw [this] at hτ; simp at hτ; linarith
      rw [hff' _ (hstrip _ (by simp; linarith [hσ.1]) (by simp; linarith [hσ.2])) hs]
      have hb := hfbd (σ + τ * I) (by simpa using hσ.1) (by simpa using hσ.2)
        (by simpa [hτ] using hT1)
      simp only [add_im, ofReal_im, mul_im, ofReal_re, I_im, mul_one, I_re, mul_zero, add_zero,
        zero_add, hτ] at hb
      have hpos : 0 < (1 + T) ^ 2 := by positivity
      have h1T : 1 + T ≤ (1 + T) ^ 2 := by nlinarith
      have hC0 : 0 ≤ C := le_trans (by positivity) hb
      have : ‖f (σ + τ * I)‖ ≤ C / (1 + T) ^ 2 := by rw [le_div_iff₀ hpos]; exact hb
      refine this.trans ?_
      rw [div_le_iff₀ hpos]
      have : C ≤ δ * T := by rwa [div_le_iff₀ hδ, mul_comm] at hTC
      nlinarith
    exact ⟨key T (abs_of_nonneg (by linarith)),
      key (-T) (by rw [abs_neg]; exact abs_of_nonneg (by linarith))⟩
  have hshift := contour_shift (f := f') (G := G) (s₀ := s₀) (c := c)
    (by simpa using h0) (by simpa using h1) (hGU.mono fun s hs ↦ by
      rw [mem_reProdIm] at hs; exact hstrip _ hs.1.1 hs.1.2)
    (fun s hs ↦ rfl) (hline σ₀ le_rfl (by linarith) h0.ne)
    (hline σ₁ (by linarith) le_rfl h1.ne') hdec
  have heq : ∀ σ : ℝ, σ₀ ≤ σ → σ ≤ σ₁ → σ ≠ s₀ →
      (∫ y : ℝ, f' (σ + y * I)) = ∫ y : ℝ, gwM (σ + y * I) * (X : ℂ) ^ (σ + y * I) *
        Z (σ + y * I) := by
    intro σ ha hb hne
    refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
    refine hff' _ (hstrip _ (by simpa using ha) (by simpa using hb)) fun h ↦ ?_
    have := congrArg Complex.re h; simp at this; exact hne this
  rw [heq σ₀ le_rfl (by linarith) h0.ne, heq σ₁ (by linarith) le_rfl h1.ne'] at hshift
  rw [eq_add_of_sub_eq hshift]

end Young.Hybrid
