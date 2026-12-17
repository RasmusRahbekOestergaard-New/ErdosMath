/-
Copyright 2026 Rasmus Rahbek Østergaard and contributors. Licensed under the Apache License 2.0.
-/
import Young.Hybrid.GaussShift

/-!
# Contour shift past two simple poles (Theorem 1.5, stage E)

`contour_shift2` extends `contour_shift` to two simple poles `s₁, s₂` in the open strip. The
second pole is removed by subtracting `c₂ (1/(s - s₂) - 1/(s - s₃))` with `s₃ = s₂ + d` to the
right of the strip; that difference is integrable on vertical lines and `contour_shift` gives
its own shift.
-/

open MeasureTheory Set Complex Filter Topology

namespace Young.Hybrid

/-- On the line `Re s = σ ≠ Re w`, `1 + |t| ≤ c ‖σ + it - w‖`. -/
theorem one_add_abs_le_norm_sub (σ t : ℝ) (w : ℂ) (hα : σ ≠ w.re) :
    1 + |t| ≤ ((1 + |w.im|) / |σ - w.re| + 1) * ‖(σ : ℂ) + t * I - w‖ := by
  have hα' : 0 < |σ - w.re| := abs_pos.2 (sub_ne_zero.2 hα)
  set z : ℂ := (σ : ℂ) + t * I - w with hz
  have hre : |σ - w.re| ≤ ‖z‖ := by
    have := abs_re_le_norm z; simpa [hz] using this
  have him : |t - w.im| ≤ ‖z‖ := by
    have := abs_im_le_norm z; simpa [hz] using this
  have h1 : 1 + |w.im| ≤ (1 + |w.im|) / |σ - w.re| * ‖z‖ := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hα']
    exact mul_le_mul_of_nonneg_left hre (by positivity)
  have h2 : |t| ≤ |w.im| + |t - w.im| := by
    have := abs_add_le w.im (t - w.im); simp at this; linarith
  nlinarith

/-- On the line `Re s = σ`, `‖σ + iT - w‖ ≥ |T| - |Im w|`. -/
theorem abs_sub_le_norm_sub (σ T : ℝ) (w : ℂ) : |T| - |w.im| ≤ ‖(σ : ℂ) + T * I - w‖ := by
  have := abs_im_le_norm ((σ : ℂ) + T * I - w)
  have h2 : |T| ≤ |w.im| + |T - w.im| := by
    have := abs_add_le w.im (T - w.im); simp at this; linarith
  simp at this; linarith

/-- The auxiliary difference `1/(s - s₂) - 1/(s - s₃)`. -/
noncomputable def poleDiff (s₂ s₃ : ℂ) (s : ℂ) : ℂ := 1 / (s - s₂) - 1 / (s - s₃)

theorem integrable_poleDiff {s₂ s₃ : ℂ} {σ : ℝ} (h2 : σ ≠ s₂.re) (h3 : σ ≠ s₃.re) :
    Integrable fun t : ℝ ↦ poleDiff s₂ s₃ (σ + t * I) := by
  have hne : ∀ (w : ℂ), σ ≠ w.re → ∀ t : ℝ, (σ : ℂ) + t * I - w ≠ 0 := fun w hw t h ↦ by
    have := congrArg Complex.re h; simp at this; exact hw (by linarith)
  have hcont : Continuous fun t : ℝ ↦ poleDiff s₂ s₃ (σ + t * I) := by
    unfold poleDiff
    refine (continuous_const.div (by fun_prop) (hne s₂ h2)).sub
      (continuous_const.div (by fun_prop) (hne s₃ h3))
  set c₂ := (1 + |s₂.im|) / |σ - s₂.re| + 1
  set c₃ := (1 + |s₃.im|) / |σ - s₃.re| + 1
  refine integrable_of_decay_g' hcont (K := ‖s₃ - s₂‖ * (c₂ * c₃)) (p := 2) le_rfl fun t _ ↦ ?_
  set x : ℂ := (σ : ℂ) + t * I - s₂
  set y : ℂ := (σ : ℂ) + t * I - s₃
  have hx : x ≠ 0 := hne s₂ h2 t
  have hy : y ≠ 0 := hne s₃ h3 t
  have hxy : poleDiff s₂ s₃ (σ + t * I) = (s₂ - s₃) / (x * y) := by
    simp only [poleDiff]
    rw [div_sub_div _ _ hx hy]
    congr 1; simp only [x, y]; ring
  have hx' := one_add_abs_le_norm_sub σ t s₂ h2
  have hy' := one_add_abs_le_norm_sub σ t s₃ h3
  have hxpos : 0 < ‖x‖ := norm_pos_iff.2 hx
  have hypos : 0 < ‖y‖ := norm_pos_iff.2 hy
  rw [hxy, norm_div, norm_mul, norm_sub_rev, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
  have : (1 + |t|) ^ 2 ≤ (c₂ * ‖x‖) * (c₃ * ‖y‖) := by
    rw [sq]; exact mul_le_mul hx' hy' (by positivity) (by positivity)
  calc ‖s₃ - s₂‖ * (1 + |t|) ^ 2 ≤ ‖s₃ - s₂‖ * ((c₂ * ‖x‖) * (c₃ * ‖y‖)) :=
        mul_le_mul_of_nonneg_left this (norm_nonneg _)
    _ = ‖s₃ - s₂‖ * (c₂ * c₃) * (‖x‖ * ‖y‖) := by ring

theorem norm_poleDiff_le {s₂ s₃ : ℂ} (hi : s₃.im = s₂.im) (σ T : ℝ) (hT : |s₂.im| < |T|) :
    ‖poleDiff s₂ s₃ (σ + T * I)‖ ≤ 2 / (|T| - |s₂.im|) := by
  have hpos : 0 < |T| - |s₂.im| := by linarith
  have k : ∀ w : ℂ, w.im = s₂.im → ‖1 / ((σ : ℂ) + T * I - w)‖ ≤ 1 / (|T| - |s₂.im|) := by
    intro w hw
    have := abs_sub_le_norm_sub σ T w
    rw [hw] at this
    rw [norm_div, norm_one]
    exact one_div_le_one_div_of_le hpos this
  unfold poleDiff
  calc _ ≤ ‖1 / ((σ : ℂ) + T * I - s₂)‖ + ‖1 / ((σ : ℂ) + T * I - s₃)‖ := norm_sub_le _ _
    _ ≤ 1 / (|T| - |s₂.im|) + 1 / (|T| - |s₂.im|) := add_le_add (k s₂ rfl) (k s₃ hi)
    _ = 2 / (|T| - |s₂.im|) := by ring

theorem tendsto_poleDiff {s₂ s₃ : ℂ} (hi : s₃.im = s₂.im) :
    ∀ ε > 0, ∃ T₀ : ℝ, ∀ T ≥ T₀, ∀ σ : ℝ,
      ‖poleDiff s₂ s₃ (σ + T * I)‖ ≤ ε ∧ ‖poleDiff s₂ s₃ (σ + ((-T : ℝ) : ℂ) * I)‖ ≤ ε := by
  intro ε hε
  refine ⟨|s₂.im| + 2 / ε + 1, fun T hT σ ↦ ?_⟩
  have h2ε : 0 < 2 / ε := by positivity
  have hT' : |s₂.im| < T := by linarith
  have key : ∀ τ : ℝ, |τ| = T → ‖poleDiff s₂ s₃ (σ + τ * I)‖ ≤ ε := by
    intro τ hτ
    refine (norm_poleDiff_le hi σ τ (by rw [hτ]; exact hT')).trans ?_
    rw [hτ, div_le_iff₀ (by linarith)]
    have : 2 / ε * ε = 2 := div_mul_cancel₀ 2 hε.ne'
    nlinarith
  exact ⟨key T (abs_of_pos (by linarith [abs_nonneg s₂.im])),
    key (-T) (by rw [abs_neg]; exact abs_of_pos (by linarith [abs_nonneg s₂.im]))⟩

/-- **Contour shift past two simple poles.** -/
theorem contour_shift2 {f G : ℂ → ℂ} {a b : ℝ} {s₁ s₂ c₁ c₂ : ℂ}
    (ha1 : a < s₁.re) (hb1 : s₁.re < b) (ha2 : a < s₂.re) (hb2 : s₂.re < b)
    (hG : DifferentiableOn ℂ G (Icc a b ×ℂ univ))
    (hfG : ∀ s, s ≠ s₁ → s ≠ s₂ → f s = G s + c₁ / (s - s₁) + c₂ / (s - s₂))
    (hfa : Integrable fun t : ℝ ↦ f (a + t * I)) (hfb : Integrable fun t : ℝ ↦ f (b + t * I))
    (hdec : ∀ ε > 0, ∃ T₀ : ℝ, ∀ T ≥ T₀, ∀ σ ∈ Icc a b,
      ‖f (σ + T * I)‖ ≤ ε ∧ ‖f (σ + ((-T : ℝ) : ℂ) * I)‖ ≤ ε) :
    (∫ t : ℝ, f (b + t * I)) - ∫ t : ℝ, f (a + t * I) = 2 * Real.pi * (c₁ + c₂) := by
  set s₃ : ℂ := s₂ + ((b - a + 1 : ℝ) : ℂ) with hs₃
  have hs₃re : s₃.re = s₂.re + (b - a + 1) := by simp [hs₃]
  have hs₃im : s₃.im = s₂.im := by simp [hs₃]
  have hb3 : b < s₃.re := by rw [hs₃re]; linarith
  have hnot3 : ∀ s ∈ Icc a b ×ℂ univ, s - s₃ ≠ 0 := fun s hs h ↦ by
    rw [mem_reProdIm] at hs
    have := congrArg Complex.re h; simp at this; linarith [hs.1.2]
  have hd3 : DifferentiableOn ℂ (fun s ↦ 1 / (s - s₃)) (Icc a b ×ℂ univ) :=
    (differentiableOn_const _).div (differentiableOn_id.sub_const _) hnot3
  -- the shift for the auxiliary difference
  have hP : (∫ t : ℝ, poleDiff s₂ s₃ (b + t * I)) - ∫ t : ℝ, poleDiff s₂ s₃ (a + t * I) =
      2 * Real.pi * 1 := by
    refine contour_shift (G := fun s ↦ -(1 / (s - s₃))) ha2 hb2 hd3.neg (fun s _ ↦ ?_)
      (integrable_poleDiff ha2.ne (by linarith)) (integrable_poleDiff hb2.ne' (by linarith))
      (fun ε hε ↦ ?_)
    · simp only [poleDiff]; ring
    · obtain ⟨T₀, hT₀⟩ := tendsto_poleDiff hs₃im ε hε
      exact ⟨T₀, fun T hT σ _ ↦ hT₀ T hT σ⟩
  -- the shift for `f - c₂ · poleDiff`, patched at `s₂`
  set G' : ℂ → ℂ := fun s ↦ G s + c₂ * (1 / (s - s₃)) with hG'
  set f' : ℂ → ℂ := fun s ↦ if s = s₂ then G' s₂ + c₁ / (s₂ - s₁) else
    f s - c₂ * poleDiff s₂ s₃ s with hf'
  have hlineeq : ∀ σ : ℝ, σ ≠ s₂.re → ∀ t : ℝ, f' (σ + t * I) = f (σ + t * I) -
      c₂ * poleDiff s₂ s₃ (σ + t * I) := by
    intro σ hσ t
    have : (σ : ℂ) + t * I ≠ s₂ := fun h ↦ hσ (by rw [← h]; simp)
    simp only [hf', if_neg this]
  have hfG' : ∀ s, s ≠ s₁ → f' s = G' s + c₁ / (s - s₁) := by
    intro s hs
    by_cases h2 : s = s₂
    · subst h2; simp only [hf', if_pos rfl]
    · simp only [hf', if_neg h2, hfG s hs h2, hG', poleDiff]
      ring
  have hne2 : ∀ σ T : ℝ, |s₂.im| < |T| → (σ : ℂ) + T * I ≠ s₂ := fun σ T hT h ↦ by
    have := congrArg Complex.im h; simp at this; rw [this] at hT; exact lt_irrefl _ hT
  have hdec' : ∀ ε > 0, ∃ T₀ : ℝ, ∀ T ≥ T₀, ∀ σ ∈ Icc a b,
      ‖f' (σ + T * I)‖ ≤ ε ∧ ‖f' (σ + ((-T : ℝ) : ℂ) * I)‖ ≤ ε := by
    intro ε hε
    obtain ⟨T₁, hT₁⟩ := hdec (ε / 2) (by positivity)
    obtain ⟨T₂, hT₂⟩ := tendsto_poleDiff hs₃im (ε / (2 * (‖c₂‖ + 1))) (by positivity)
    refine ⟨max (max T₁ T₂) (|s₂.im| + 1), fun T hT σ hσ ↦ ?_⟩
    have h1 : T₁ ≤ T := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hT
    have h2 : T₂ ≤ T := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hT
    have h3 : |s₂.im| + 1 ≤ T := le_trans (le_max_right _ _) hT
    have key : ∀ τ : ℝ, |τ| = T → ‖f (σ + τ * I)‖ ≤ ε / 2 →
        ‖poleDiff s₂ s₃ (σ + τ * I)‖ ≤ ε / (2 * (‖c₂‖ + 1)) → ‖f' (σ + τ * I)‖ ≤ ε := by
      intro τ hτ hf hp
      have hne : (σ : ℂ) + τ * I ≠ s₂ := hne2 σ τ (by rw [hτ]; linarith)
      simp only [hf', if_neg hne]
      have hc : ‖c₂‖ * (ε / (2 * (‖c₂‖ + 1))) ≤ ε / 2 := by
        rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by norm_num)]
        nlinarith [norm_nonneg c₂]
      calc _ ≤ ‖f (σ + τ * I)‖ + ‖c₂ * poleDiff s₂ s₃ (σ + τ * I)‖ := norm_sub_le _ _
        _ ≤ ε / 2 + ‖c₂‖ * (ε / (2 * (‖c₂‖ + 1))) := by
          rw [norm_mul]; gcongr
        _ ≤ ε := by linarith
    have hT0 : 0 ≤ T := by linarith [abs_nonneg s₂.im]
    exact ⟨key T (abs_of_nonneg hT0) (hT₁ T h1 σ hσ).1 (hT₂ T h2 σ).1,
      key (-T) (by rw [abs_neg, abs_of_nonneg hT0]) (hT₁ T h1 σ hσ).2 (hT₂ T h2 σ).2⟩
  have hPa := integrable_poleDiff (s₂ := s₂) (s₃ := s₃) ha2.ne (by linarith)
  have hPb := integrable_poleDiff (s₂ := s₂) (s₃ := s₃) hb2.ne' (by linarith)
  have hF := contour_shift (f := f') (G := G') (c := c₁) ha1 hb1 (hG.add (hd3.const_mul c₂))
    hfG'
    ((hfa.sub (hPa.const_mul c₂)).congr (Eventually.of_forall fun t ↦ (hlineeq a ha2.ne t).symm))
    ((hfb.sub (hPb.const_mul c₂)).congr (Eventually.of_forall fun t ↦ (hlineeq b hb2.ne' t).symm))
    hdec'
  simp only [hlineeq a ha2.ne, hlineeq b hb2.ne'] at hF
  rw [integral_sub hfb (hPb.const_mul c₂), integral_sub hfa (hPa.const_mul c₂),
    integral_const_mul, integral_const_mul] at hF
  linear_combination hF + c₂ * hP

/-- **Contour shift past two simple poles against the Gaussian weight.** -/
theorem gauss_shift2 {X σ₀ σ₁ : ℝ} {s₁ s₂ : ℂ} (hX : 0 < X) (h01 : σ₀ < s₁.re)
    (h11 : s₁.re < σ₁) (h02 : σ₀ < s₂.re) (h12 : s₂.re < σ₁)
    {U : Set ℂ} (hU : IsOpen U) (hsub : {s : ℂ | σ₀ ≤ s.re ∧ s.re ≤ σ₁} ⊆ U)
    {Z E₁ E₂ F : ℂ → ℂ}
    (hZ : ∀ s ∈ U, s ≠ s₁ → s ≠ s₂ → Z s = (s - s₁)⁻¹ * E₁ s + (s - s₂)⁻¹ * E₂ s + F s)
    (hE₁ : DifferentiableOn ℂ E₁ U) (hE₂ : DifferentiableOn ℂ E₂ U)
    (hF : DifferentiableOn ℂ F U)
    {K : ℝ} {A : ℕ}
    (hbound : ∀ s : ℂ, σ₀ ≤ s.re → s.re ≤ σ₁ → 1 ≤ |s.im| → ‖Z s‖ ≤ K * (1 + |s.im|) ^ A) :
    (∫ y : ℝ, gwM (σ₁ + y * I) * (X : ℂ) ^ (σ₁ + y * I) * Z (σ₁ + y * I)) =
      2 * Real.pi * (gwM s₁ * (X : ℂ) ^ s₁ * E₁ s₁ + gwM s₂ * (X : ℂ) ^ s₂ * E₂ s₂) +
        ∫ y : ℝ, gwM (σ₀ + y * I) * (X : ℂ) ^ (σ₀ + y * I) * Z (σ₀ + y * I) := by
  have hX0 : (X : ℂ) ≠ 0 := by exact_mod_cast hX.ne'
  have hXd : Differentiable ℂ fun s : ℂ ↦ (X : ℂ) ^ s :=
    fun s ↦ differentiableAt_id.const_cpow (Or.inl hX0)
  have hgd : Differentiable ℂ gwM := by unfold gwM; fun_prop
  have hs₁U : s₁ ∈ U := hsub ⟨h01.le, h11.le⟩
  have hs₂U : s₂ ∈ U := hsub ⟨h02.le, h12.le⟩
  set f : ℂ → ℂ := fun s ↦ gwM s * (X : ℂ) ^ s * Z s with hfdef
  set k₁ : ℂ → ℂ := fun s ↦ gwM s * (X : ℂ) ^ s * E₁ s with hk₁def
  set k₂ : ℂ → ℂ := fun s ↦ gwM s * (X : ℂ) ^ s * E₂ s with hk₂def
  set G : ℂ → ℂ := fun s ↦ gwM s * (X : ℂ) ^ s * F s + dslope k₁ s₁ s + dslope k₂ s₂ s
    with hGdef
  set c₁ : ℂ := k₁ s₁ with hc₁def
  set c₂ : ℂ := k₂ s₂ with hc₂def
  have hk₁U : DifferentiableOn ℂ k₁ U :=
    ((hgd.differentiableOn).mul hXd.differentiableOn).mul hE₁
  have hk₂U : DifferentiableOn ℂ k₂ U :=
    ((hgd.differentiableOn).mul hXd.differentiableOn).mul hE₂
  have hGU : DifferentiableOn ℂ G U :=
    ((((hgd.differentiableOn).mul hXd.differentiableOn).mul hF).add
      ((differentiableOn_dslope (hU.mem_nhds hs₁U)).2 hk₁U)).add
      ((differentiableOn_dslope (hU.mem_nhds hs₂U)).2 hk₂U)
  set f' : ℂ → ℂ := fun s ↦ G s + c₁ / (s - s₁) + c₂ / (s - s₂) with hf'def
  have hff' : ∀ s ∈ U, s ≠ s₁ → s ≠ s₂ → f' s = f s := by
    intro s hs hs1 hs2
    have hs1' : s - s₁ ≠ 0 := sub_ne_zero.2 hs1
    have hs2' : s - s₂ ≠ 0 := sub_ne_zero.2 hs2
    simp only [hf'def, hGdef, hfdef, dslope_of_ne _ hs1, dslope_of_ne _ hs2, slope_def_field,
      hZ s hs hs1 hs2, hc₁def, hc₂def, hk₁def, hk₂def]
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
  have hnre : ∀ σ y : ℝ, ∀ w : ℂ, σ ≠ w.re → (σ : ℂ) + y * I ≠ w := fun σ y w hw h ↦
    hw (by rw [← h]; simp)
  have hnim : ∀ σ y : ℝ, ∀ w : ℂ, |w.im| < |y| → (σ : ℂ) + y * I ≠ w := fun σ y w hw h ↦ by
    rw [← h] at hw; simp at hw
  have hline : ∀ σ : ℝ, σ₀ ≤ σ → σ ≤ σ₁ → σ ≠ s₁.re → σ ≠ s₂.re →
      Integrable fun y : ℝ ↦ f' (σ + y * I) := by
    intro σ ha hb hne1 hne2
    have hpath : Continuous fun y : ℝ ↦ (σ : ℂ) + y * I := by fun_prop
    have hcont : Continuous fun y : ℝ ↦ f' (σ + y * I) := by
      refine ((hGU.continuousOn.comp_continuous hpath fun y ↦ ?_).add
        (continuous_const.div (hpath.sub continuous_const) fun y hy ↦ ?_)).add
        (continuous_const.div (hpath.sub continuous_const) fun y hy ↦ ?_)
      · exact hstrip _ (by simp; linarith) (by simp; linarith)
      · exact hnre σ y s₁ hne1 (sub_eq_zero.1 hy)
      · exact hnre σ y s₂ hne2 (sub_eq_zero.1 hy)
    refine integrable_of_decay_g' hcont (K := C) (p := 2) le_rfl fun y hy ↦ ?_
    rw [hff' _ (hstrip _ (by simp; linarith) (by simp; linarith)) (hnre σ y s₁ hne1)
      (hnre σ y s₂ hne2)]
    simpa using hfbd (σ + y * I) (by simpa using ha) (by simpa using hb) (by simpa using hy)
  have hdec : ∀ δ > 0, ∃ T₀ : ℝ, ∀ T ≥ T₀, ∀ σ ∈ Icc σ₀ σ₁,
      ‖f' (σ + T * I)‖ ≤ δ ∧ ‖f' (σ + ((-T : ℝ) : ℂ) * I)‖ ≤ δ := by
    intro δ hδ
    refine ⟨max (max 1 (C / δ)) (|s₁.im| + |s₂.im| + 1), fun T hT σ hσ ↦ ?_⟩
    have hT1 : 1 ≤ T := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hT
    have hTC : C / δ ≤ T := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hT
    have hTs : |s₁.im| + |s₂.im| + 1 ≤ T := le_trans (le_max_right _ _) hT
    have key : ∀ τ : ℝ, |τ| = T → ‖f' (σ + τ * I)‖ ≤ δ := by
      intro τ hτ
      rw [hff' _ (hstrip _ (by simp; linarith [hσ.1]) (by simp; linarith [hσ.2]))
        (hnim σ τ s₁ (by rw [hτ]; linarith [abs_nonneg s₂.im]))
        (hnim σ τ s₂ (by rw [hτ]; linarith [abs_nonneg s₁.im]))]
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
  have hshift := contour_shift2 (f := f') (G := G) (s₁ := s₁) (s₂ := s₂) (c₁ := c₁) (c₂ := c₂)
    h01 h11 h02 h12 (hGU.mono fun s hs ↦ by
      rw [mem_reProdIm] at hs; exact hstrip _ hs.1.1 hs.1.2)
    (fun s _ _ ↦ rfl) (hline σ₀ le_rfl (by linarith) h01.ne h02.ne)
    (hline σ₁ (by linarith) le_rfl h11.ne' h12.ne') hdec
  have heq : ∀ σ : ℝ, σ₀ ≤ σ → σ ≤ σ₁ → σ ≠ s₁.re → σ ≠ s₂.re →
      (∫ y : ℝ, f' (σ + y * I)) = ∫ y : ℝ, gwM (σ + y * I) * (X : ℂ) ^ (σ + y * I) *
        Z (σ + y * I) := by
    intro σ ha hb hne1 hne2
    refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
    exact hff' _ (hstrip _ (by simpa using ha) (by simpa using hb)) (hnre σ y s₁ hne1)
      (hnre σ y s₂ hne2)
  rw [heq σ₀ le_rfl (by linarith) h01.ne h02.ne, heq σ₁ (by linarith) le_rfl h11.ne' h12.ne']
    at hshift
  rw [eq_add_of_sub_eq hshift]

end Young.Hybrid
