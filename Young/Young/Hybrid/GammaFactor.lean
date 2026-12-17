/-
Copyright 2026 Rasmus Rahbek Østergaard and contributors. Licensed under the Apache License 2.0.
-/
import Young.Hybrid.GammaRatio

/-!
# The gamma factor `γ_s(r)` of Young's (4.4) (Theorem 1.5, stage A1)

* `norm_deriv_digamma_sub_inv_le`: `|ψ'(z) - 1/z| ≤ C_δ/|z|²` for `Re z ≥ δ`, by the Cauchy
  estimate applied to `ψ(z) - log z + 1/(2z)`.
-/

open Filter Topology MeasureTheory Set Metric

namespace Young.Hybrid

/-- `ψ(z) - log z + 1/(2z)`. -/
noncomputable def digammaErr (z : ℂ) : ℂ := Complex.digamma z - Complex.log z + 1 / (2 * z)

theorem slitPlane_of_re_pos {z : ℂ} (hz : 0 < z.re) : z ∈ Complex.slitPlane :=
  Complex.mem_slitPlane_iff.mpr (Or.inl hz)

theorem ne_zero_of_re_pos {z : ℂ} (hz : 0 < z.re) : z ≠ 0 := by
  rintro rfl; simp at hz

theorem differentiableOn_digammaErr : DifferentiableOn ℂ digammaErr rhp := by
  intro z hz
  have hz' : 0 < z.re := hz
  refine DifferentiableAt.differentiableWithinAt ?_
  unfold digammaErr
  refine ((differentiableOn_digamma_rhp.differentiableAt (isOpen_rhp.mem_nhds hz)).sub
    (Complex.differentiableAt_log (slitPlane_of_re_pos hz'))).add ?_
  exact (differentiableAt_const _).div (differentiableAt_id.const_mul _)
    (mul_ne_zero two_ne_zero (ne_zero_of_re_pos hz'))

theorem hasDerivAt_digammaErr {z : ℂ} (hz : 0 < z.re) :
    HasDerivAt digammaErr (deriv Complex.digamma z - z⁻¹ - 1 / (2 * z ^ 2)) z := by
  have hz0 := ne_zero_of_re_pos hz
  have h1 := (differentiableOn_digamma_rhp.differentiableAt (isOpen_rhp.mem_nhds hz)).hasDerivAt
  have h2 := Complex.hasDerivAt_log (slitPlane_of_re_pos hz)
  have h3 : HasDerivAt (fun w : ℂ ↦ 1 / (2 * w)) (-(1 / (2 * z ^ 2))) z := by
    have := ((hasDerivAt_id z).const_mul 2).inv (mul_ne_zero two_ne_zero hz0)
    convert this using 1
    · ext w; simp [one_div]
    · simp; field_simp
  have := (h1.sub h2).add h3
  have e : digammaErr = Complex.digamma - Complex.log + fun w ↦ 1 / (2 * w) := by
    ext w; simp [digammaErr]
  rw [e]
  convert this using 1

/-- `|ψ'(z) - 1/z| ≤ C_δ/|z|²` for `Re z ≥ δ > 0`. -/
theorem norm_deriv_digamma_sub_inv_le {δ : ℝ} (hδ : 0 < δ) {z : ℂ} (hz : δ ≤ z.re) :
    ‖deriv Complex.digamma z - 1 / z‖ ≤ (1 / 2 + 2 * (8 / δ + 4) / (3 * δ)) / ‖z‖ ^ 2 := by
  have hz' : 0 < z.re := hδ.trans_le hz
  have hz0 := ne_zero_of_re_pos hz'
  set R := ‖z‖ with hR
  have hRpos : 0 < R := norm_pos_iff.mpr hz0
  have hRδ : δ ≤ R := hz.trans (Complex.re_le_norm z)
  set ρ := z.re / 2 with hρ
  have hρpos : 0 < ρ := by positivity
  have hρR : ρ ≤ R / 2 := by
    have := Complex.re_le_norm z; rw [hρ]; linarith
  -- the Cauchy estimate on the circle of radius `ρ`
  have hball : closedBall z ρ ⊆ rhp := by
    intro w hw
    rw [mem_closedBall, dist_eq_norm] at hw
    show 0 < w.re
    have := Complex.abs_re_le_norm (w - z)
    rw [Complex.sub_re] at this
    have := (abs_le.mp (this.trans hw)).1
    linarith
  set Cz := (8 / R ^ 3 + 4 / R ^ 2) / 3 with hCz
  have hsph : ∀ w ∈ sphere z ρ, ‖digammaErr w‖ ≤ Cz := by
    intro w hw
    have hw' : 0 < w.re := hball (sphere_subset_closedBall hw)
    rw [mem_sphere, dist_eq_norm] at hw
    have hwR : R / 2 ≤ ‖w‖ := by
      have := norm_sub_norm_le z (z - w)
      rw [sub_sub_cancel, norm_sub_rev, hw] at this
      linarith
    have hwpos : 0 < ‖w‖ := by linarith
    refine (norm_digamma_sub_log_le hw').trans ?_
    rw [hCz]
    have h3 : 1 / ‖w‖ ^ 3 ≤ 8 / R ^ 3 := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith [pow_le_pow_left₀ (by positivity) hwR 3]
    have h2 : 1 / ‖w‖ ^ 2 ≤ 4 / R ^ 2 := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith [pow_le_pow_left₀ (by positivity) hwR 2]
    linarith
  have hC := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hρpos
    (differentiableOn_digammaErr.diffContOnCl_ball hball) hsph
  rw [(hasDerivAt_digammaErr hz').deriv] at hC
  have hsplit : deriv Complex.digamma z - 1 / z =
      (deriv Complex.digamma z - z⁻¹ - 1 / (2 * z ^ 2)) + 1 / (2 * z ^ 2) := by
    rw [one_div z]; ring
  rw [hsplit]
  refine (norm_add_le _ _).trans ?_
  have hlast : ‖1 / (2 * z ^ 2)‖ = 1 / 2 / R ^ 2 := by
    rw [norm_div, norm_one, norm_mul, Complex.norm_two, norm_pow]; ring
  rw [hlast]
  have hCz' : Cz / ρ ≤ 2 * (8 / δ + 4) / (3 * δ) / R ^ 2 := by
    have h8 : 8 / R ^ 3 ≤ 8 / δ / R ^ 2 := by
      rw [div_div, div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith [pow_pos hRpos 2]
    have hCz2 : Cz ≤ (8 / δ + 4) / 3 / R ^ 2 := by
      rw [hCz]
      have : (8 / δ + 4) / 3 / R ^ 2 = (8 / δ / R ^ 2 + 4 / R ^ 2) / 3 := by ring
      rw [this]
      linarith
    have hρδ : δ / 2 ≤ ρ := by rw [hρ]; linarith
    calc Cz / ρ ≤ (8 / δ + 4) / 3 / R ^ 2 / (δ / 2) :=
          div_le_div₀ (by positivity) hCz2 (by positivity) hρδ
      _ = 2 * (8 / δ + 4) / (3 * δ) / R ^ 2 := by field_simp
  have : (1 / 2 + 2 * (8 / δ + 4) / (3 * δ)) / R ^ 2 =
      2 * (8 / δ + 4) / (3 * δ) / R ^ 2 + 1 / 2 / R ^ 2 := by ring
  rw [this]
  linarith


/-! ### The gamma factor and its size -/

/-- Young's gamma factor (4.4): `γ_s(r) = Γ_ℝ(s+ir)Γ_ℝ(s-ir) / (Γ_ℝ(1-s+ir)Γ_ℝ(1-s-ir))`. -/
noncomputable def gammaFac (s : ℂ) (r : ℝ) : ℂ :=
  Complex.Gammaℝ (s + r * Complex.I) * Complex.Gammaℝ (s - r * Complex.I) /
    (Complex.Gammaℝ (1 - s + r * Complex.I) * Complex.Gammaℝ (1 - s - r * Complex.I))

theorem norm_Gammaℝ (x t : ℝ) :
    ‖Complex.Gammaℝ (x + t * Complex.I)‖ =
      Real.pi ^ (-x / 2) * ‖Complex.Gamma ((x / 2 : ℝ) + (t / 2 : ℝ) * Complex.I)‖ := by
  rw [Complex.Gammaℝ_def, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos Real.pi_pos]
  congr 2
  · simp
  · congr 1; push_cast; ring

theorem norm_Gamma_conj' (x t : ℝ) :
    ‖Complex.Gamma (x + ((-t : ℝ) : ℂ) * Complex.I)‖ = ‖Complex.Gamma (x + t * Complex.I)‖ := by
  have : ((x : ℂ) + ((-t : ℝ) : ℂ) * Complex.I) = (starRingEnd ℂ) (x + t * Complex.I) := by
    apply Complex.ext <;> simp
  rw [this, Complex.Gamma_conj, Complex.norm_conj]

/-- `|γ_s(r)|` in terms of four values of `Γ` on vertical lines. -/
theorem norm_gammaFac (σ y r : ℝ) :
    ‖gammaFac (σ + y * Complex.I) r‖ = Real.pi ^ (1 - 2 * σ) *
      (‖Complex.Gamma ((σ / 2 : ℝ) + ((y + r) / 2 : ℝ) * Complex.I)‖ /
        ‖Complex.Gamma (((1 - σ) / 2 : ℝ) + ((y + r) / 2 : ℝ) * Complex.I)‖) *
      (‖Complex.Gamma ((σ / 2 : ℝ) + ((y - r) / 2 : ℝ) * Complex.I)‖ /
        ‖Complex.Gamma (((1 - σ) / 2 : ℝ) + ((y - r) / 2 : ℝ) * Complex.I)‖) := by
  unfold gammaFac
  have e1 : (σ : ℂ) + y * Complex.I + r * Complex.I = (σ : ℂ) + ((y + r : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  have e2 : (σ : ℂ) + y * Complex.I - r * Complex.I = (σ : ℂ) + ((y - r : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  have e3 : 1 - ((σ : ℂ) + y * Complex.I) + r * Complex.I =
      ((1 - σ : ℝ) : ℂ) + ((-(y - r) : ℝ) : ℂ) * Complex.I := by push_cast; ring
  have e4 : 1 - ((σ : ℂ) + y * Complex.I) - r * Complex.I =
      ((1 - σ : ℝ) : ℂ) + ((-(y + r) : ℝ) : ℂ) * Complex.I := by push_cast; ring
  rw [e1, e2, e3, e4, norm_div, norm_mul, norm_mul, norm_Gammaℝ, norm_Gammaℝ, norm_Gammaℝ,
    norm_Gammaℝ]
  have c3 : ((-(y - r) : ℝ) / 2 : ℝ) = -((y - r) / 2) := by ring
  have c4 : ((-(y + r) : ℝ) / 2 : ℝ) = -((y + r) / 2) := by ring
  rw [c3, c4, norm_Gamma_conj', norm_Gamma_conj']
  have hπ : Real.pi ^ (1 - 2 * σ) =
      (Real.pi ^ (-σ / 2) * Real.pi ^ (-σ / 2)) / (Real.pi ^ (-(1 - σ) / 2) *
        Real.pi ^ (-(1 - σ) / 2)) := by
    rw [← Real.rpow_add Real.pi_pos, ← Real.rpow_add Real.pi_pos, ← Real.rpow_sub Real.pi_pos]
    congr 1; ring
  rw [hπ]
  field_simp

/-- For `0 < σ₀ ≤ σ ≤ 1/2`, `|Γ(σ/2 + ib)| / |Γ((1-σ)/2 + ib)| ≤ e^{K} (1 + |b|)^{σ - 1/2}`. -/
theorem Gamma_quot_le {σ₀ σ : ℝ} (hσ₀ : 0 < σ₀) (hσ₀σ : σ₀ ≤ σ) (hσ : σ ≤ 1 / 2) (b : ℝ) :
    let K := 1 / (2 * (σ₀ / 2)) + (1 / (σ₀ / 2) ^ 3 + 1 / (σ₀ / 2) ^ 2) / 3 +
      Real.log (1 / 2 + 1) + Real.log (2 / (σ₀ / 2))
    ‖Complex.Gamma ((σ / 2 : ℝ) + b * Complex.I)‖ /
        ‖Complex.Gamma (((1 - σ) / 2 : ℝ) + b * Complex.I)‖ ≤
      Real.exp K * (1 + |b|) ^ (σ - 1 / 2) := by
  intro K
  have hσ₀1 : σ₀ / 2 ≤ 1 := by linarith
  obtain ⟨hlo, -⟩ := norm_Gamma_ratio_bounds (δ := σ₀ / 2) (A := 1 / 2) (by positivity) hσ₀1
    (a := (1 - σ) / 2) (a' := σ / 2) (b := b) (by linarith) (by linarith) (by linarith)
  have hpos : 0 < ‖Complex.Gamma (((1 - σ) / 2 : ℝ) + b * Complex.I)‖ := by
    refine norm_pos_iff.mpr (Complex.Gamma_ne_zero_of_re_pos ?_)
    simp; linarith
  rw [div_le_iff₀ hpos]
  have hd : (1 - σ) / 2 - σ / 2 = 1 / 2 - σ := by ring
  rw [hd] at hlo
  have hK0 : 0 ≤ K := by
    have h1 : 0 ≤ Real.log (1 / 2 + 1) := Real.log_nonneg (by norm_num)
    have h2 : 0 ≤ Real.log (2 / (σ₀ / 2)) := Real.log_nonneg (by
      rw [le_div_iff₀ (by positivity)]; linarith)
    positivity
  have hb1 : (1 : ℝ) ≤ 1 + |b| := by linarith [abs_nonneg b]
  -- `‖Γ(σ/2+ib)‖ ≤ ‖Γ((1-σ)/2+ib)‖ e^{K(1/2-σ)} (1+|b|)^{σ-1/2}`
  have hG := norm_nonneg (Complex.Gamma ((σ / 2 : ℝ) + b * Complex.I))
  have key : ‖Complex.Gamma ((σ / 2 : ℝ) + b * Complex.I)‖ ≤
      ‖Complex.Gamma (((1 - σ) / 2 : ℝ) + b * Complex.I)‖ *
        (Real.exp (K * (1 / 2 - σ)) * (1 + |b|) ^ (σ - 1 / 2)) := by
    have hprod : Real.exp (-(K * (1 / 2 - σ))) * (1 + |b|) ^ (1 / 2 - σ) *
        (Real.exp (K * (1 / 2 - σ)) * (1 + |b|) ^ (σ - 1 / 2)) = 1 := by
      have : Real.exp (-(K * (1 / 2 - σ))) * Real.exp (K * (1 / 2 - σ)) = 1 := by
        rw [← Real.exp_add]; simp
      have h2 : (1 + |b|) ^ (1 / 2 - σ) * (1 + |b|) ^ (σ - 1 / 2) = 1 := by
        rw [← Real.rpow_add (by linarith)]; simp
      calc _ = (Real.exp (-(K * (1 / 2 - σ))) * Real.exp (K * (1 / 2 - σ))) *
            ((1 + |b|) ^ (1 / 2 - σ) * (1 + |b|) ^ (σ - 1 / 2)) := by ring
        _ = 1 := by rw [this, h2, one_mul]
    have hX : 0 ≤ Real.exp (K * (1 / 2 - σ)) * (1 + |b|) ^ (σ - 1 / 2) := by positivity
    calc ‖Complex.Gamma ((σ / 2 : ℝ) + b * Complex.I)‖
        = ‖Complex.Gamma ((σ / 2 : ℝ) + b * Complex.I)‖ *
            (Real.exp (-(K * (1 / 2 - σ))) * (1 + |b|) ^ (1 / 2 - σ)) *
            (Real.exp (K * (1 / 2 - σ)) * (1 + |b|) ^ (σ - 1 / 2)) := by
          rw [mul_assoc, hprod, mul_one]
      _ ≤ _ := mul_le_mul_of_nonneg_right hlo hX
  refine key.trans ?_
  rw [mul_comm]
  refine mul_le_mul_of_nonneg_right ?_ hpos.le
  refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_) (by positivity)
  nlinarith

/-- `(1 + |y ± r|/2)^{-e} ≤ (1 + |y|)^e (1 + |r|)^{-e} 2^e` for `e ≥ 0` (Peetre). -/
theorem peetre {y r e : ℝ} (he : 0 ≤ e) (t : ℝ) (ht : |t| = |y + r| ∨ |t| = |y - r|) :
    (1 + |t / 2|) ^ (-e) ≤ 2 ^ e * (1 + |y|) ^ e * (1 + |r|) ^ (-e) := by
  have h1 : (1 + |r|) ≤ 2 * (1 + |y|) * (1 + |t / 2|) := by
    have : |r| ≤ |y| + |t| := by
      rcases ht with h | h
      · rw [h]
        have e : r = (y + r) + (-y) := by ring
        have := abs_add_le (y + r) (-y)
        rw [abs_neg, ← e] at this; linarith
      · rw [h]
        have e : r = -(y - r) + y := by ring
        have := abs_add_le (-(y - r)) y
        rw [abs_neg, ← e] at this; linarith
    rw [abs_div, abs_two]
    nlinarith [abs_nonneg y, abs_nonneg t]
  have hpos : 0 < 1 + |t / 2| := by positivity
  rw [Real.rpow_neg (by positivity), Real.rpow_neg (by positivity),
    ← div_eq_mul_inv, le_div_iff₀ (by positivity), ← Real.mul_rpow (by positivity) (by positivity)]
  rw [inv_mul_le_iff₀ (by positivity), ← Real.mul_rpow (by positivity) (by positivity)]
  · exact Real.rpow_le_rpow (by positivity) (by linarith) he

/-- **Size of the gamma factor** for `0 < σ₀ ≤ σ ≤ 1/2`:
`|γ_s(r)| ≤ C (1 + |y|) (1 + |r|)^{2σ - 1}`. -/
theorem norm_gammaFac_le {σ₀ : ℝ} (hσ₀ : 0 < σ₀) (hσ₀2 : σ₀ ≤ 1 / 2) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ σ y r : ℝ, σ₀ ≤ σ → σ ≤ 1 / 2 →
      ‖gammaFac (σ + y * Complex.I) r‖ ≤ C * (1 + |y|) * (1 + |r|) ^ (2 * σ - 1) := by
  set K := 1 / (2 * (σ₀ / 2)) + (1 / (σ₀ / 2) ^ 3 + 1 / (σ₀ / 2) ^ 2) / 3 +
      Real.log (1 / 2 + 1) + Real.log (2 / (σ₀ / 2)) with hK
  refine ⟨Real.pi * Real.exp K ^ 2 * 2, by positivity, fun σ y r hσ₀σ hσ ↦ ?_⟩
  rw [norm_gammaFac]
  have q1 := Gamma_quot_le hσ₀ hσ₀σ hσ ((y + r) / 2)
  have q2 := Gamma_quot_le hσ₀ hσ₀σ hσ ((y - r) / 2)
  simp only at q1 q2
  rw [← hK] at q1 q2
  set e := 1 / 2 - σ with he
  have he0 : 0 ≤ e := by linarith
  have he1 : e ≤ 1 / 2 := by linarith
  have p1 := peetre (y := y) (r := r) he0 (y + r) (Or.inl rfl)
  have p2 := peetre (y := y) (r := r) he0 (y - r) (Or.inr rfl)
  have hs : σ - 1 / 2 = -e := by rw [he]; ring
  rw [hs] at q1 q2
  have hπ : Real.pi ^ (1 - 2 * σ) ≤ Real.pi := by
    rw [show (1 - 2 * σ) = 2 * e by rw [he]; ring]
    calc Real.pi ^ (2 * e) ≤ Real.pi ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by linarith [Real.pi_gt_three]) (by linarith)
      _ = Real.pi := Real.rpow_one _
  have hy : (2 : ℝ) ^ e * (1 + |y|) ^ e * (2 ^ e * (1 + |y|) ^ e) ≤ 2 * (1 + |y|) := by
    have h2 : (2 : ℝ) ^ e * 2 ^ e ≤ 2 := by
      rw [← Real.rpow_add (by norm_num)]
      calc (2 : ℝ) ^ (e + e) ≤ 2 ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
        _ = 2 := Real.rpow_one 2
    have hy2 : (1 + |y|) ^ e * (1 + |y|) ^ e ≤ 1 + |y| := by
      rw [← Real.rpow_add (by positivity)]
      calc (1 + |y|) ^ (e + e) ≤ (1 + |y|) ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by linarith [abs_nonneg y]) (by linarith)
        _ = 1 + |y| := Real.rpow_one _
    calc _ = (2 ^ e * 2 ^ e) * ((1 + |y|) ^ e * (1 + |y|) ^ e) := by ring
      _ ≤ 2 * (1 + |y|) := mul_le_mul h2 hy2 (by positivity) (by norm_num)
  have hr : (1 + |r|) ^ (-e) * (1 + |r|) ^ (-e) = (1 + |r|) ^ (2 * σ - 1) := by
    rw [← Real.rpow_add (by positivity)]; congr 1; rw [he]; ring
  have hq1 : ‖Complex.Gamma ((σ / 2 : ℝ) + ((y + r) / 2 : ℝ) * Complex.I)‖ /
      ‖Complex.Gamma (((1 - σ) / 2 : ℝ) + ((y + r) / 2 : ℝ) * Complex.I)‖ ≤
      Real.exp K * (2 ^ e * (1 + |y|) ^ e * (1 + |r|) ^ (-e)) :=
    q1.trans (mul_le_mul_of_nonneg_left p1 (by positivity))
  have hq2 : ‖Complex.Gamma ((σ / 2 : ℝ) + ((y - r) / 2 : ℝ) * Complex.I)‖ /
      ‖Complex.Gamma (((1 - σ) / 2 : ℝ) + ((y - r) / 2 : ℝ) * Complex.I)‖ ≤
      Real.exp K * (2 ^ e * (1 + |y|) ^ e * (1 + |r|) ^ (-e)) :=
    q2.trans (mul_le_mul_of_nonneg_left p2 (by positivity))
  calc _ ≤ Real.pi * (Real.exp K * (2 ^ e * (1 + |y|) ^ e * (1 + |r|) ^ (-e))) *
        (Real.exp K * (2 ^ e * (1 + |y|) ^ e * (1 + |r|) ^ (-e))) := by
        gcongr
    _ = Real.pi * Real.exp K ^ 2 * ((2 ^ e * (1 + |y|) ^ e * (2 ^ e * (1 + |y|) ^ e)) *
        ((1 + |r|) ^ (-e) * (1 + |r|) ^ (-e))) := by ring
    _ ≤ Real.pi * Real.exp K ^ 2 * ((2 * (1 + |y|)) * ((1 + |r|) ^ (-e) * (1 + |r|) ^ (-e))) := by
        gcongr
    _ = Real.pi * Real.exp K ^ 2 * 2 * (1 + |y|) * (1 + |r|) ^ (2 * σ - 1) := by rw [hr]; ring

end Young.Hybrid
