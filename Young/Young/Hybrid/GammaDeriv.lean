/-
Copyright 2026 Rasmus Rahbek Østergaard and contributors. Licensed under the Apache License 2.0.
-/
import Young.Hybrid.GammaFactor

/-!
# Derivatives of the gamma factor `γ_s(r)` (Theorem 1.5, stage A1)

For `0 < σ₀ ≤ σ ≤ 1/2` and all real `y`, `r` (with `s = σ + iy`):
`|∂_r^j γ_s(r)| ≤ C (1 + |y|)^5 (1 + |r|)^{2σ - 1 - j}` for `j ≤ 2`.

The proof writes `γ' = γ L` with `L = (i/2)(ψ(a₊) - ψ(b₊) - ψ(a₋) + ψ(b₋))`, where
`a₊ = (s + ir)/2`, `b₊ = (1 - s + ir)/2`, `a₋ = (s - ir)/2`, `b₋ = (1 - s - ir)/2`.
Each pair `a, b` differs by `s - 1/2`, and the segment between them stays at distance
`≥ (σ₀/4)(1 + |r|)/(1 + |y|)` from `0`; so the mean value theorem with `|ψ'(z)| ≪ 1/|z|`
bounds `L`, and `ψ'(z) = 1/z + O(|z|^{-2})` bounds `L'`.
-/

open Filter Topology Set Metric

namespace Young.Hybrid

/-- The constant in `|ψ'(z) - 1/z| ≤ C/|z|²`. -/
noncomputable def digC (δ : ℝ) : ℝ := 1 / 2 + 2 * (8 / δ + 4) / (3 * δ)

/-- The constant in `|ψ'(z)| ≤ K/|z|`. -/
noncomputable def digK (δ : ℝ) : ℝ := 1 + digC δ / δ

theorem digC_nonneg {δ : ℝ} (hδ : 0 < δ) : 0 ≤ digC δ := by unfold digC; positivity

theorem digK_nonneg {δ : ℝ} (hδ : 0 < δ) : 0 ≤ digK δ := by
  unfold digK; have := digC_nonneg hδ; positivity

theorem norm_deriv_digamma_le {δ : ℝ} (hδ : 0 < δ) {z : ℂ} (hz : δ ≤ z.re) :
    ‖deriv Complex.digamma z‖ ≤ digK δ / ‖z‖ := by
  have hz0 := ne_zero_of_re_pos (hδ.trans_le hz)
  have hR : 0 < ‖z‖ := norm_pos_iff.mpr hz0
  have hRδ : δ ≤ ‖z‖ := hz.trans (Complex.re_le_norm z)
  have h := norm_deriv_digamma_sub_inv_le hδ hz
  rw [← digC] at h
  have hC0 := digC_nonneg hδ
  have e : deriv Complex.digamma z = (deriv Complex.digamma z - 1 / z) + 1 / z := by ring
  rw [e]
  refine (norm_add_le _ _).trans ?_
  rw [norm_div, norm_one]
  have h2 : digC δ / ‖z‖ ^ 2 ≤ digC δ / δ / ‖z‖ := by
    rw [div_div, pow_two]
    exact div_le_div_of_nonneg_left hC0 (by positivity) (by nlinarith)
  have h3 : digK δ / ‖z‖ = digC δ / δ / ‖z‖ + 1 / ‖z‖ := by unfold digK; ring
  linarith

/-- Mean value bound for `ψ` along a segment. -/
theorem norm_digamma_sub_le {δ m : ℝ} (hδ : 0 < δ) (hm0 : 0 < m) {a b : ℂ}
    (hre : ∀ z ∈ segment ℝ a b, δ ≤ z.re) (hm : ∀ z ∈ segment ℝ a b, m ≤ ‖z‖) :
    ‖Complex.digamma b - Complex.digamma a‖ ≤ digK δ / m * ‖b - a‖ := by
  refine Convex.norm_image_sub_le_of_norm_deriv_le (fun z hz ↦ ?_) (fun z hz ↦ ?_)
    (convex_segment a b) (left_mem_segment ℝ a b) (right_mem_segment ℝ a b)
  · exact differentiableOn_digamma_rhp.differentiableAt
      (isOpen_rhp.mem_nhds (hδ.trans_le (hre z hz)))
  · refine (norm_deriv_digamma_le hδ (hre z hz)).trans ?_
    exact div_le_div_of_nonneg_left (digK_nonneg hδ) hm0 (hm z hz)

/-- `|ψ'(b) - ψ'(a)| ≤ (|b - a| + 2C)/m²` when `|a|, |b| ≥ m`. -/
theorem norm_deriv_digamma_sub_le {δ m : ℝ} (hδ : 0 < δ) (hm0 : 0 < m) {a b : ℂ}
    (ha : δ ≤ a.re) (hb : δ ≤ b.re) (hma : m ≤ ‖a‖) (hmb : m ≤ ‖b‖) :
    ‖deriv Complex.digamma b - deriv Complex.digamma a‖ ≤ (‖b - a‖ + 2 * digC δ) / m ^ 2 := by
  have ha0 := ne_zero_of_re_pos (hδ.trans_le ha)
  have hb0 := ne_zero_of_re_pos (hδ.trans_le hb)
  have hA := norm_deriv_digamma_sub_inv_le hδ ha
  have hB := norm_deriv_digamma_sub_inv_le hδ hb
  rw [← digC] at hA hB
  have hC0 := digC_nonneg hδ
  have e : deriv Complex.digamma b - deriv Complex.digamma a =
      (1 / b - 1 / a) + (deriv Complex.digamma b - 1 / b) - (deriv Complex.digamma a - 1 / a) := by
    ring
  rw [e]
  have hn1 := norm_sub_le ((1 / b - 1 / a) + (deriv Complex.digamma b - 1 / b))
    (deriv Complex.digamma a - 1 / a)
  have hn2 := norm_add_le (1 / b - 1 / a) (deriv Complex.digamma b - 1 / b)
  have hm2 : m ^ 2 ≤ ‖a‖ * ‖b‖ := by rw [pow_two]; exact mul_le_mul hma hmb hm0.le (by positivity)
  have h1 : ‖1 / b - 1 / a‖ ≤ ‖b - a‖ / m ^ 2 := by
    have : 1 / b - 1 / a = -(b - a) / (a * b) := by field_simp; ring
    rw [this, norm_div, norm_neg, norm_mul]
    exact div_le_div_of_nonneg_left (norm_nonneg _) (by positivity) hm2
  have h2 : digC δ / ‖b‖ ^ 2 ≤ digC δ / m ^ 2 :=
    div_le_div_of_nonneg_left hC0 (by positivity) (pow_le_pow_left₀ hm0.le hmb 2)
  have h3 : digC δ / ‖a‖ ^ 2 ≤ digC δ / m ^ 2 :=
    div_le_div_of_nonneg_left hC0 (by positivity) (pow_le_pow_left₀ hm0.le hma 2)
  have h4 : (‖b - a‖ + 2 * digC δ) / m ^ 2 = ‖b - a‖ / m ^ 2 + digC δ / m ^ 2 + digC δ / m ^ 2 := by
    ring
  linarith

/-! ### Distance from `0` along the segments -/

/-- The radius `m = (σ₀/4)(1 + |r|)/(1 + |y|)`. -/
noncomputable def segRad (σ₀ y r : ℝ) : ℝ := σ₀ * (1 + |r|) / (4 * (1 + |y|))

theorem segRad_pos {σ₀ : ℝ} (hσ₀ : 0 < σ₀) (y r : ℝ) : 0 < segRad σ₀ y r := by
  unfold segRad; positivity

theorem segRad_le {σ₀ y r : ℝ} (hσ₀ : 0 < σ₀) (hσ₀2 : σ₀ ≤ 1 / 2) {z : ℂ}
    (hre : σ₀ / 2 ≤ z.re) (him : (|r| - |y|) / 2 ≤ |z.im|) : segRad σ₀ y r ≤ ‖z‖ := by
  unfold segRad
  have hy := abs_nonneg y
  have hr := abs_nonneg r
  have h1 : z.re ≤ ‖z‖ := Complex.re_le_norm z
  have h2 : |z.im| ≤ ‖z‖ := Complex.abs_im_le_norm z
  rw [div_le_iff₀ (by positivity)]
  rcases le_or_gt |r| (2 * |y| + 1) with h | h
  · nlinarith
  · have : (1 + |r|) / 8 ≤ ‖z‖ := by linarith
    nlinarith

theorem mem_segment_re_im {a b z : ℂ} (hz : z ∈ segment ℝ a b) :
    ∃ t : ℝ, 0 ≤ t ∧ t ≤ 1 ∧ z.re = (1 - t) * a.re + t * b.re ∧
      z.im = (1 - t) * a.im + t * b.im := by
  rw [segment_eq_image] at hz
  obtain ⟨t, ⟨ht0, ht1⟩, rfl⟩ := hz
  exact ⟨t, ht0, ht1, by simp, by simp⟩

/-- Along a segment whose endpoints have real parts in `[c, ∞)` and imaginary parts `u ± v`,
the real part stays `≥ c` and the imaginary part stays `≥ |u| - |v|` in size. -/
theorem segment_bounds {a b : ℂ} {c u v : ℝ} (ha : c ≤ a.re) (hb : c ≤ b.re)
    (hai : a.im = u + v) (hbi : b.im = u - v) {z : ℂ} (hz : z ∈ segment ℝ a b) :
    c ≤ z.re ∧ |u| - |v| ≤ |z.im| := by
  obtain ⟨t, ht0, ht1, hre, him⟩ := mem_segment_re_im hz
  refine ⟨by rw [hre]; nlinarith, ?_⟩
  rw [him, hai, hbi]
  have e : (1 - t) * (u + v) + t * (u - v) = u + (1 - 2 * t) * v := by ring
  rw [e]
  have h1 : |(1 - 2 * t) * v| ≤ |v| := by
    rw [abs_mul]
    have : |1 - 2 * t| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
    nlinarith [abs_nonneg v, abs_nonneg (1 - 2 * t)]
  have := abs_sub_abs_le_abs_sub u (-((1 - 2 * t) * v))
  rw [abs_neg, sub_neg_eq_add] at this
  linarith

/-! ### Derivatives -/

theorem hasDerivAt_Gammaℝ {z : ℂ} (hz : 0 < z.re) :
    HasDerivAt Complex.Gammaℝ (Complex.Gammaℝ z *
      (Complex.digamma (z / 2) / 2 - Complex.log Real.pi / 2)) z := by
  have hz2 : 0 < (z / 2).re := by simp; linarith
  have h1 : HasDerivAt (fun w : ℂ ↦ (Real.pi : ℂ) ^ (-w / 2))
      ((Real.pi : ℂ) ^ (-z / 2) * Complex.log Real.pi * (-1 / 2)) z := by
    have := ((hasDerivAt_id z).neg.div_const 2).const_cpow (c := (Real.pi : ℂ))
      (Or.inl (by exact_mod_cast Real.pi_ne_zero))
    convert this using 1 <;> first | rfl | (funext w; simp) | simp
  have h2 : HasDerivAt (fun w : ℂ ↦ Complex.Gamma (w / 2))
      (Complex.digamma (z / 2) * Complex.Gamma (z / 2) * (1 / 2)) z :=
    (hasDerivAt_Gamma_rhp hz2).comp z ((hasDerivAt_id z).div_const 2)
  have h := h1.mul h2
  have e : Complex.Gammaℝ = fun w : ℂ ↦ (Real.pi : ℂ) ^ (-w / 2) * Complex.Gamma (w / 2) := by
    ext w; rfl
  rw [e]
  convert h using 1
  ring

/-- The gamma factor as a function of complex `w`. -/
noncomputable def gammaFacC (s w : ℂ) : ℂ :=
  Complex.Gammaℝ (s + w * Complex.I) * Complex.Gammaℝ (s - w * Complex.I) /
    (Complex.Gammaℝ (1 - s + w * Complex.I) * Complex.Gammaℝ (1 - s - w * Complex.I))

theorem gammaFac_eq_C (s : ℂ) (r : ℝ) : gammaFac s r = gammaFacC s r := rfl

/-- `L = γ'/γ`. -/
noncomputable def gfL (s w : ℂ) : ℂ :=
  Complex.I / 2 * (Complex.digamma ((s + w * Complex.I) / 2) -
    Complex.digamma ((1 - s + w * Complex.I) / 2) -
    (Complex.digamma ((s - w * Complex.I) / 2) - Complex.digamma ((1 - s - w * Complex.I) / 2)))

/-- `L'`. -/
noncomputable def gfL' (s w : ℂ) : ℂ :=
  -(1 / 4) * ((deriv Complex.digamma ((s + w * Complex.I) / 2) -
    deriv Complex.digamma ((1 - s + w * Complex.I) / 2)) +
    (deriv Complex.digamma ((s - w * Complex.I) / 2) -
      deriv Complex.digamma ((1 - s - w * Complex.I) / 2)))

theorem hasDerivAt_Gammaℝ_lin {c k w : ℂ} (h : 0 < (c + w * k).re) :
    HasDerivAt (fun w ↦ Complex.Gammaℝ (c + w * k)) (Complex.Gammaℝ (c + w * k) *
      (Complex.digamma ((c + w * k) / 2) / 2 - Complex.log Real.pi / 2) * k) w := by
  have := (hasDerivAt_Gammaℝ h).comp w (((hasDerivAt_id w).mul_const k).const_add c)
  convert this using 1 <;> first | rfl | (funext w; simp) | simp

theorem hasDerivAt_digamma_lin {c k w : ℂ} (h : 0 < ((c + w * k) / 2).re) :
    HasDerivAt (fun w ↦ Complex.digamma ((c + w * k) / 2))
      (deriv Complex.digamma ((c + w * k) / 2) * (k / 2)) w := by
  have hd := (differentiableOn_digamma_rhp.differentiableAt (isOpen_rhp.mem_nhds h)).hasDerivAt
  have := hd.comp w ((((hasDerivAt_id w).mul_const k).const_add c).div_const 2)
  convert this using 1 <;> first | rfl | (funext w; simp) | simp

/-- The four real parts are positive for real `w` when `0 < Re s < 1`. -/
theorem gf_re_pos {s : ℂ} (h0 : 0 < s.re) (h1 : s.re < 1) (r : ℝ) :
    0 < (s + (r : ℂ) * Complex.I).re ∧ 0 < (s + (r : ℂ) * -Complex.I).re ∧
    0 < (1 - s + (r : ℂ) * Complex.I).re ∧ 0 < (1 - s + (r : ℂ) * -Complex.I).re := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp <;> linarith

theorem hasDerivAt_gammaFac {s : ℂ} (h0 : 0 < s.re) (h1 : s.re < 1) (r : ℝ) :
    HasDerivAt (fun r : ℝ ↦ gammaFac s r) (gammaFac s r * gfL s r) r := by
  obtain ⟨p1, p2, p3, p4⟩ := gf_re_pos h0 h1 r
  have d1 := hasDerivAt_Gammaℝ_lin (c := s) (k := Complex.I) (w := r) p1
  have d2 := hasDerivAt_Gammaℝ_lin (c := s) (k := -Complex.I) (w := r) p2
  have d3 := hasDerivAt_Gammaℝ_lin (c := 1 - s) (k := Complex.I) (w := r) p3
  have d4 := hasDerivAt_Gammaℝ_lin (c := 1 - s) (k := -Complex.I) (w := r) p4
  have n3 := Complex.Gammaℝ_ne_zero_of_re_pos p3
  have n4 := Complex.Gammaℝ_ne_zero_of_re_pos p4
  have h := (d1.mul d2).div (d3.mul d4) (mul_ne_zero n3 n4)
  have e : gammaFacC s = fun w ↦ Complex.Gammaℝ (s + w * Complex.I) *
      Complex.Gammaℝ (s + w * -Complex.I) / (Complex.Gammaℝ (1 - s + w * Complex.I) *
        Complex.Gammaℝ (1 - s + w * -Complex.I)) := by
    ext w; simp only [gammaFacC, mul_neg, ← sub_eq_add_neg]
  have h' : HasDerivAt (gammaFacC s) (gammaFac s r * gfL s r) r := by
    rw [e]
    convert h using 1
    simp only [Pi.mul_apply, Pi.div_apply, gammaFac_eq_C, gammaFacC, gfL, mul_neg,
      ← sub_eq_add_neg] at n4 ⊢
    field_simp
    ring
  exact h'.comp_ofReal

theorem hasDerivAt_gfL {s : ℂ} (h0 : 0 < s.re) (h1 : s.re < 1) (r : ℝ) :
    HasDerivAt (fun r : ℝ ↦ gfL s r) (gfL' s r) r := by
  obtain ⟨p1, p2, p3, p4⟩ := gf_re_pos h0 h1 r
  have q : ∀ z : ℂ, 0 < z.re → 0 < (z / 2).re := fun z hz ↦ by simp; linarith
  have d1 := hasDerivAt_digamma_lin (c := s) (k := Complex.I) (w := r) (q _ p1)
  have d2 := hasDerivAt_digamma_lin (c := s) (k := -Complex.I) (w := r) (q _ p2)
  have d3 := hasDerivAt_digamma_lin (c := 1 - s) (k := Complex.I) (w := r) (q _ p3)
  have d4 := hasDerivAt_digamma_lin (c := 1 - s) (k := -Complex.I) (w := r) (q _ p4)
  have h := ((d1.sub d3).sub (d2.sub d4)).const_mul (Complex.I / 2)
  have e : gfL s = fun w ↦ Complex.I / 2 * (Complex.digamma ((s + w * Complex.I) / 2) -
      Complex.digamma ((1 - s + w * Complex.I) / 2) -
      (Complex.digamma ((s + w * -Complex.I) / 2) -
        Complex.digamma ((1 - s + w * -Complex.I) / 2))) := by
    ext w; simp only [gfL, mul_neg, ← sub_eq_add_neg]
  have h' : HasDerivAt (gfL s) (gfL' s r) r := by
    rw [e]
    convert h using 1
    simp only [gfL', mul_neg, ← sub_eq_add_neg]
    ring_nf
    rw [Complex.I_sq]
    ring
  exact h'.comp_ofReal

theorem hasDerivAt_gammaFac_mul_gfL {s : ℂ} (h0 : 0 < s.re) (h1 : s.re < 1) (r : ℝ) :
    HasDerivAt (fun r : ℝ ↦ gammaFac s r * gfL s r)
      (gammaFac s r * (gfL s r ^ 2 + gfL' s r)) r := by
  have := (hasDerivAt_gammaFac h0 h1 r).mul (hasDerivAt_gfL h0 h1 r)
  convert this using 1
  ring

/-! ### Bounds for `L` and `L'` -/

theorem pair_bounds {σ₀ y r u : ℝ} (hσ₀ : 0 < σ₀) (hσ₀2 : σ₀ ≤ 1 / 2) {a b : ℂ}
    (ha : σ₀ / 2 ≤ a.re) (hb : σ₀ / 2 ≤ b.re) (hai : a.im = u + y / 2) (hbi : b.im = u - y / 2)
    (hu : |u| = |r| / 2) (hba : ‖b - a‖ ≤ 1 + |y|) :
    ‖Complex.digamma b - Complex.digamma a‖ ≤ digK (σ₀ / 2) / segRad σ₀ y r * (1 + |y|) ∧
    ‖deriv Complex.digamma b - deriv Complex.digamma a‖ ≤
      (1 + |y| + 2 * digC (σ₀ / 2)) / segRad σ₀ y r ^ 2 := by
  have hm0 := segRad_pos hσ₀ y r
  have hδ : 0 < σ₀ / 2 := by positivity
  have hv : |y / 2| = |y| / 2 := by rw [abs_div, abs_two]
  have hseg : ∀ z ∈ segment ℝ a b, σ₀ / 2 ≤ z.re ∧ segRad σ₀ y r ≤ ‖z‖ := by
    intro z hz
    obtain ⟨h1, h2⟩ := segment_bounds ha hb hai hbi hz
    refine ⟨h1, segRad_le hσ₀ hσ₀2 h1 ?_⟩
    rw [hu, hv] at h2; linarith
  have hK := digK_nonneg hδ
  constructor
  · refine (norm_digamma_sub_le hδ hm0 (fun z hz ↦ (hseg z hz).1)
      (fun z hz ↦ (hseg z hz).2)).trans ?_
    exact mul_le_mul_of_nonneg_left hba (by positivity)
  · refine (norm_deriv_digamma_sub_le hδ hm0 ha hb (hseg a (left_mem_segment ℝ a b)).2
      (hseg b (right_mem_segment ℝ a b)).2).trans ?_
    gcongr

theorem gf_pts (σ y r : ℝ) :
    let s : ℂ := σ + y * Complex.I
    ((s + r * Complex.I) / 2).re = σ / 2 ∧ ((s + r * Complex.I) / 2).im = r / 2 + y / 2 ∧
    ((1 - s + r * Complex.I) / 2).re = (1 - σ) / 2 ∧
      ((1 - s + r * Complex.I) / 2).im = r / 2 - y / 2 ∧
    ((s - r * Complex.I) / 2).re = σ / 2 ∧ ((s - r * Complex.I) / 2).im = -(r / 2) + y / 2 ∧
    ((1 - s - r * Complex.I) / 2).re = (1 - σ) / 2 ∧
      ((1 - s - r * Complex.I) / 2).im = -(r / 2) - y / 2 := by
  intro s
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp [s] <;> ring

theorem gf_diff_le {σ y : ℝ} (h0 : 0 ≤ σ) (h1 : σ ≤ 1) (r : ℝ) :
    ‖(1 - ((σ : ℂ) + y * Complex.I) + r * Complex.I) / 2 -
        ((σ : ℂ) + y * Complex.I + r * Complex.I) / 2‖ ≤ 1 + |y| ∧
    ‖(1 - ((σ : ℂ) + y * Complex.I) - r * Complex.I) / 2 -
        ((σ : ℂ) + y * Complex.I - r * Complex.I) / 2‖ ≤ 1 + |y| := by
  have key : ‖((1 / 2 - σ : ℝ) : ℂ) + ((-y : ℝ) : ℂ) * Complex.I‖ ≤ 1 + |y| := by
    refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
    simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im, Complex.add_im, Complex.mul_im]
    simp only [mul_zero, zero_mul, sub_zero, add_zero, mul_one, zero_add, abs_neg]
    have : |1 / 2 - σ| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
    linarith
  constructor <;> convert key using 2 <;> push_cast <;> ring

theorem norm_gfL_le {σ₀ σ y : ℝ} (hσ₀ : 0 < σ₀) (hσ₀2 : σ₀ ≤ 1 / 2) (h1 : σ₀ ≤ σ)
    (h2 : σ ≤ 1 / 2) (r : ℝ) :
    ‖gfL (σ + y * Complex.I) r‖ ≤ digK (σ₀ / 2) / segRad σ₀ y r * (1 + |y|) ∧
    ‖gfL' (σ + y * Complex.I) r‖ ≤ (1 + |y| + 2 * digC (σ₀ / 2)) / (2 * segRad σ₀ y r ^ 2) := by
  obtain ⟨e1, e2, e3, e4, e5, e6, e7, e8⟩ := gf_pts σ y r
  obtain ⟨d1, d2⟩ := gf_diff_le (σ := σ) (y := y) (by linarith) (by linarith) r
  have hu1 : |r / 2| = |r| / 2 := by rw [abs_div, abs_two]
  have hu2 : |-(r / 2)| = |r| / 2 := by rw [abs_neg, hu1]
  obtain ⟨P1, Q1⟩ := pair_bounds hσ₀ hσ₀2 (by rw [e1]; linarith) (by rw [e3]; linarith) e2 e4
    hu1 d1
  obtain ⟨P2, Q2⟩ := pair_bounds hσ₀ hσ₀2 (by rw [e5]; linarith) (by rw [e7]; linarith) e6 e8
    hu2 d2
  have hm0 := segRad_pos hσ₀ y r
  constructor
  · unfold gfL
    rw [norm_mul, norm_div, Complex.norm_I, Complex.norm_two]
    have := norm_sub_le
      (Complex.digamma (((σ : ℂ) + y * Complex.I + r * Complex.I) / 2) -
        Complex.digamma ((1 - ((σ : ℂ) + y * Complex.I) + r * Complex.I) / 2))
      (Complex.digamma (((σ : ℂ) + y * Complex.I - r * Complex.I) / 2) -
        Complex.digamma ((1 - ((σ : ℂ) + y * Complex.I) - r * Complex.I) / 2))
    rw [norm_sub_rev (Complex.digamma (((σ : ℂ) + y * Complex.I + r * Complex.I) / 2)),
      norm_sub_rev (Complex.digamma (((σ : ℂ) + y * Complex.I - r * Complex.I) / 2))] at this
    linarith
  · unfold gfL'
    rw [norm_mul, norm_neg, norm_div, norm_one, Complex.norm_ofNat]
    have := norm_add_le
      (deriv Complex.digamma (((σ : ℂ) + y * Complex.I + r * Complex.I) / 2) -
        deriv Complex.digamma ((1 - ((σ : ℂ) + y * Complex.I) + r * Complex.I) / 2))
      (deriv Complex.digamma (((σ : ℂ) + y * Complex.I - r * Complex.I) / 2) -
        deriv Complex.digamma ((1 - ((σ : ℂ) + y * Complex.I) - r * Complex.I) / 2))
    rw [norm_sub_rev (deriv Complex.digamma (((σ : ℂ) + y * Complex.I + r * Complex.I) / 2)),
      norm_sub_rev (deriv Complex.digamma (((σ : ℂ) + y * Complex.I - r * Complex.I) / 2))]
      at this
    have e : (1 + |y| + 2 * digC (σ₀ / 2)) / (2 * segRad σ₀ y r ^ 2) =
        1 / 4 * ((1 + |y| + 2 * digC (σ₀ / 2)) / segRad σ₀ y r ^ 2 +
          (1 + |y| + 2 * digC (σ₀ / 2)) / segRad σ₀ y r ^ 2) := by
      field_simp; ring
    rw [e]
    gcongr
    linarith

/-! ### The derivative bounds -/

theorem gf_alg {P Q G g l l' C0 A B : ℝ} (hP : 1 ≤ P) (hQ : 1 ≤ Q) (hG : 0 ≤ G) (hC0 : 0 ≤ C0)
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hg0 : 0 ≤ g) (hl0 : 0 ≤ l) (hl'0 : 0 ≤ l')
    (hg : g ≤ C0 * P * G) (hl : l ≤ A * P ^ 2 / Q) (hl' : l' ≤ B * P ^ 3 / Q ^ 2) :
    g ≤ C0 * (1 + A + A ^ 2 + B) * P ^ 5 * G ∧
    g * l ≤ C0 * (1 + A + A ^ 2 + B) * P ^ 5 * G / Q ∧
    g * (l ^ 2 + l') ≤ C0 * (1 + A + A ^ 2 + B) * P ^ 5 * G / Q ^ 2 := by
  have hQ0 : 0 < Q := by linarith
  have hP0 : 0 ≤ P := by linarith
  have p1 : P ≤ P ^ 5 := le_self_pow₀ hP (by norm_num)
  have p3 : P ^ 3 ≤ P ^ 5 := pow_le_pow_right₀ hP (by norm_num)
  have p4 : P ^ 4 ≤ P ^ 5 := pow_le_pow_right₀ hP (by norm_num)
  have hD : 1 ≤ 1 + A + A ^ 2 + B := by nlinarith
  refine ⟨?_, ?_, ?_⟩
  · calc g ≤ C0 * P * G := hg
      _ ≤ C0 * (1 + A + A ^ 2 + B) * P ^ 5 * G := by
        have : C0 * P ≤ C0 * (1 + A + A ^ 2 + B) * P ^ 5 := by
          calc C0 * P = C0 * 1 * P := by ring
            _ ≤ C0 * (1 + A + A ^ 2 + B) * P ^ 5 := by gcongr
        exact mul_le_mul_of_nonneg_right this hG
  · calc g * l ≤ (C0 * P * G) * (A * P ^ 2 / Q) := mul_le_mul hg hl hl0 (by positivity)
      _ = C0 * A * P ^ 3 * G / Q := by ring
      _ ≤ C0 * (1 + A + A ^ 2 + B) * P ^ 5 * G / Q := by
        gcongr
        · linarith [sq_nonneg A]
  · have hl2 : l ^ 2 ≤ A ^ 2 * P ^ 4 / Q ^ 2 := by
      calc l ^ 2 ≤ (A * P ^ 2 / Q) ^ 2 := pow_le_pow_left₀ hl0 hl 2
        _ = A ^ 2 * P ^ 4 / Q ^ 2 := by ring
    have hsum : l ^ 2 + l' ≤ (A ^ 2 + B) * P ^ 4 / Q ^ 2 := by
      have : B * P ^ 3 / Q ^ 2 ≤ B * P ^ 4 / Q ^ 2 :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
          (pow_le_pow_right₀ hP (by norm_num)) hB) (by positivity)
      have e : (A ^ 2 + B) * P ^ 4 / Q ^ 2 = A ^ 2 * P ^ 4 / Q ^ 2 + B * P ^ 4 / Q ^ 2 := by ring
      linarith
    calc g * (l ^ 2 + l') ≤ (C0 * P * G) * ((A ^ 2 + B) * P ^ 4 / Q ^ 2) :=
          mul_le_mul hg hsum (by positivity) (by positivity)
      _ = C0 * (A ^ 2 + B) * (P * P ^ 4) * G / Q ^ 2 := by ring
      _ ≤ C0 * (1 + A + A ^ 2 + B) * P ^ 5 * G / Q ^ 2 := by
        rw [← pow_succ']
        gcongr
        linarith

/-- **Derivative bounds for the gamma factor** (Young (4.8), with polynomial dependence on `y`):
for `0 < σ₀ ≤ σ ≤ 1/2` and all real `y`, `r`, with `s = σ + iy`,
`|γ_s(r)|`, `|γ_s'(r)|(1 + |r|)` and `|γ_s''(r)|(1 + |r|)²` are `≤ C (1 + |y|)^5 (1 + |r|)^{2σ-1}`.
Here `γ_s' = γ_s L` and `γ_s'' = γ_s (L² + L')` (`hasDerivAt_gammaFac`,
`hasDerivAt_gammaFac_mul_gfL`). -/
theorem gammaFac_deriv_bounds {σ₀ : ℝ} (hσ₀ : 0 < σ₀) (hσ₀2 : σ₀ ≤ 1 / 2) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ σ y r : ℝ, σ₀ ≤ σ → σ ≤ 1 / 2 →
      ‖gammaFac (σ + y * Complex.I) r‖ ≤ C * (1 + |y|) ^ 5 * (1 + |r|) ^ (2 * σ - 1) ∧
      ‖gammaFac (σ + y * Complex.I) r * gfL (σ + y * Complex.I) r‖ ≤
        C * (1 + |y|) ^ 5 * (1 + |r|) ^ (2 * σ - 1) / (1 + |r|) ∧
      ‖gammaFac (σ + y * Complex.I) r *
          (gfL (σ + y * Complex.I) r ^ 2 + gfL' (σ + y * Complex.I) r)‖ ≤
        C * (1 + |y|) ^ 5 * (1 + |r|) ^ (2 * σ - 1) / (1 + |r|) ^ 2 := by
  obtain ⟨C0, hC0, hγ⟩ := norm_gammaFac_le hσ₀ hσ₀2
  set K := digK (σ₀ / 2)
  set Cd := digC (σ₀ / 2)
  have hK : 0 ≤ K := digK_nonneg (by positivity)
  have hCd : 0 ≤ Cd := digC_nonneg (by positivity)
  set A := 4 * K / σ₀
  set B := 8 * (1 + 2 * Cd) / σ₀ ^ 2
  refine ⟨C0 * (1 + A + A ^ 2 + B), by positivity, fun σ y r h1 h2 ↦ ?_⟩
  obtain ⟨hL, hL'⟩ := norm_gfL_le hσ₀ hσ₀2 h1 h2 (y := y) r
  have hP : 1 ≤ 1 + |y| := by linarith [abs_nonneg y]
  have hQ : 1 ≤ 1 + |r| := by linarith [abs_nonneg r]
  have hm : segRad σ₀ y r = σ₀ * (1 + |r|) / (4 * (1 + |y|)) := rfl
  have hL2 : ‖gfL (σ + y * Complex.I) r‖ ≤ A * (1 + |y|) ^ 2 / (1 + |r|) := by
    refine hL.trans (le_of_eq ?_)
    rw [hm]; simp only [A, K]; field_simp
  have hL'2 : ‖gfL' (σ + y * Complex.I) r‖ ≤ B * (1 + |y|) ^ 3 / (1 + |r|) ^ 2 := by
    refine hL'.trans ?_
    rw [hm]
    have e : (1 + |y| + 2 * Cd) / (2 * (σ₀ * (1 + |r|) / (4 * (1 + |y|))) ^ 2) =
        8 * (1 + |y| + 2 * Cd) * (1 + |y|) ^ 2 / σ₀ ^ 2 / (1 + |r|) ^ 2 := by
      field_simp; ring
    rw [e]
    have e2 : B * (1 + |y|) ^ 3 / (1 + |r|) ^ 2 =
        8 * ((1 + 2 * Cd) * (1 + |y|)) * (1 + |y|) ^ 2 / σ₀ ^ 2 / (1 + |r|) ^ 2 := by ring
    rw [e2]
    gcongr
    nlinarith
  have := gf_alg hP hQ (by positivity) hC0 (by positivity) (by positivity) (norm_nonneg _)
    (norm_nonneg _) (norm_nonneg _) (hγ σ y r h1 h2) hL2 hL'2
  obtain ⟨c1, c2, c3⟩ := this
  refine ⟨c1, ?_, ?_⟩
  · rw [norm_mul]; exact c2
  · rw [norm_mul]
    refine le_trans ?_ c3
    gcongr
    refine (norm_add_le _ _).trans ?_
    rw [norm_pow]

end Young.Hybrid
