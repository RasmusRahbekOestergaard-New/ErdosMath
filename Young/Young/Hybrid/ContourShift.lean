/-
Copyright 2026 Rasmus Rahbek Østergaard and contributors. Licensed under the Apache License 2.0.
-/
import Mathlib

/-!
# Shifting a vertical contour past a simple pole (blueprint, stage 6)

`contour_shift`: let `a < Re s₀ < b`, and let `f = G + c/(s - s₀)` off `s₀`, where `G` is
holomorphic on the closed strip `a ≤ Re s ≤ b`. If `f` is integrable on the lines `Re s = a` and
`Re s = b` and `f(σ + iT) → 0` as `|T| → ∞` uniformly in `σ ∈ [a, b]`, then
`∫ f(b + it) dt - ∫ f(a + it) dt = 2π c`, that is
`(1/2πi) ∫_{(b)} f - (1/2πi) ∫_{(a)} f = c = Res_{s₀} f`.

The proof applies Cauchy's theorem for rectangles (Mathlib) to `G` on `[a, b] × [-T, T]` and lets
`T → ∞`. The polar part is integrated by hand:
`∫_l^r du/(β + iu) = arctan(r/β) - arctan(l/β) - (i/2)(log(β² + r²) - log(β² + l²))`
(`integral_inv_line`), which tends to `π sign β` on `[-T - y₀, T - y₀]` (`tendsto_integral_inv_line`).
-/

open MeasureTheory Set Complex Filter Topology intervalIntegral

namespace Young.Hybrid

/-- `∫_l^r du/(β + iu) = arctan(r/β) - arctan(l/β) - (i/2)(log(β² + r²) - log(β² + l²))`. -/
theorem integral_inv_line {β : ℝ} (hβ : β ≠ 0) (l r : ℝ) :
    ∫ u in l..r, 1 / ((β : ℂ) + u * I) =
      ((Real.arctan (r / β) - Real.arctan (l / β) : ℝ) : ℂ) -
        I * (((Real.log (β ^ 2 + r ^ 2) - Real.log (β ^ 2 + l ^ 2)) / 2 : ℝ) : ℂ) := by
  have hpos : ∀ u : ℝ, 0 < β ^ 2 + u ^ 2 := fun u ↦ by positivity
  have hne : ∀ u : ℝ, (β : ℂ) + u * I ≠ 0 := fun u h ↦ by
    have := congrArg Complex.re h
    simp at this
    exact hβ this
  set F : ℝ → ℂ := fun u ↦ ((Real.arctan (u / β) : ℝ) : ℂ) -
    I * (((Real.log (β ^ 2 + u ^ 2)) / 2 : ℝ) : ℂ)
  have hF : ∀ u : ℝ, HasDerivAt F (1 / ((β : ℂ) + u * I)) u := by
    intro u
    have h1 : HasDerivAt (fun u : ℝ ↦ Real.arctan (u / β)) (1 / (1 + (u / β) ^ 2) * (1 / β)) u :=
      ((hasDerivAt_id u).div_const β).arctan.congr_deriv (by simp [div_eq_mul_inv])
    have hq0 : HasDerivAt (fun u : ℝ ↦ β ^ 2 + u ^ 2) (2 * u) u := by
      simpa using (hasDerivAt_pow 2 u).const_add (β ^ 2)
    have h2 : HasDerivAt (fun u : ℝ ↦ Real.log (β ^ 2 + u ^ 2) / 2)
        ((2 * u) / (β ^ 2 + u ^ 2) / 2) u := (hq0.log (hpos u).ne').div_const 2
    have h3 := (h1.ofReal_comp).sub (h2.ofReal_comp.const_mul I)
    convert h3 using 1
    have hβc : (β : ℂ) ≠ 0 := by exact_mod_cast hβ
    have hq : ((β : ℂ) ^ 2 + (u : ℂ) ^ 2) ≠ 0 := by exact_mod_cast (hpos u).ne'
    have hq' : (1 + ((u : ℂ) / β) ^ 2) ≠ 0 := by
      rw [div_pow, ← mul_div_cancel_left₀ (1 : ℂ) (pow_ne_zero 2 hβc), ← add_div]
      exact div_ne_zero (by rw [mul_one]; exact hq) (pow_ne_zero 2 hβc)
    push_cast
    have key : ((β : ℂ) + u * I) * ((β : ℂ) - u * I) = (β : ℂ) ^ 2 + (u : ℂ) ^ 2 := by
      ring_nf; rw [I_sq]; ring
    calc 1 / ((β : ℂ) + u * I) = ((β : ℂ) - u * I) / ((β : ℂ) ^ 2 + (u : ℂ) ^ 2) := by
          rw [eq_div_iff hq, ← key]; field_simp [hne u]
      _ = _ := by field_simp
  rw [integral_eq_sub_of_hasDerivAt (fun u _ ↦ hF u)]
  · simp only [F]
    push_cast
    ring
  · exact (continuous_const.div (continuous_const.add (continuous_ofReal.mul continuous_const))
      hne).intervalIntegrable l r

theorem tendsto_log_ratio (β y₀ : ℝ) :
    Tendsto (fun T : ℝ ↦ Real.log (β ^ 2 + (T - y₀) ^ 2) - Real.log (β ^ 2 + (-T - y₀) ^ 2))
      atTop (𝓝 0) := by
  set φ : ℝ → ℝ := fun x ↦ (β ^ 2 * x ^ 2 + (1 - y₀ * x) ^ 2) / (β ^ 2 * x ^ 2 + (1 + y₀ * x) ^ 2)
  have hφ : ContinuousAt φ 0 := by
    refine ContinuousAt.div (by fun_prop) (by fun_prop) ?_
    simp
  have hφ0 : φ 0 = 1 := by simp [φ]
  have h1 : Tendsto (fun T : ℝ ↦ Real.log (φ T⁻¹)) atTop (𝓝 0) := by
    have := ((Real.continuousAt_log (by rw [hφ0]; norm_num)).comp hφ).tendsto.comp
      tendsto_inv_atTop_zero
    simpa [Function.comp_def, hφ0] using this
  refine h1.congr' ?_
  filter_upwards [eventually_gt_atTop (|y₀| + 1)] with T hT
  have hy := le_abs_self y₀
  have hy' := neg_abs_le y₀
  have hT0 : 0 < T := by linarith [abs_nonneg y₀]
  have hA : 0 < β ^ 2 + (T - y₀) ^ 2 := by nlinarith [sq_nonneg β]
  have hB : 0 < β ^ 2 + (-T - y₀) ^ 2 := by nlinarith [sq_nonneg β]
  rw [← Real.log_div hA.ne' hB.ne']
  congr 1
  simp only [φ]
  have hT0' : T ≠ 0 := hT0.ne'
  have hTy : 0 < T + y₀ := by linarith
  have hTy' : 0 < T - y₀ := by linarith
  have e1 : 1 + y₀ * T⁻¹ = (T + y₀) / T := by field_simp
  have e2 : 1 - y₀ * T⁻¹ = (T - y₀) / T := by field_simp
  rw [e1, e2]
  field_simp
  ring

/-- `∫_{-T}^{T} dy/(β + i(y - y₀)) → π sign β`. -/
theorem tendsto_integral_inv_line {β : ℝ} (hβ : β ≠ 0) (y₀ : ℝ) :
    Tendsto (fun T : ℝ ↦ ∫ y in -T..T, 1 / ((β : ℂ) + ((y - y₀ : ℝ) : ℂ) * I)) atTop
      (𝓝 (((if 0 < β then Real.pi else -Real.pi : ℝ)) : ℂ)) := by
  have heq : ∀ T : ℝ, ∫ y in -T..T, 1 / ((β : ℂ) + ((y - y₀ : ℝ) : ℂ) * I) =
      ((Real.arctan ((T - y₀) / β) - Real.arctan ((-T - y₀) / β) : ℝ) : ℂ) -
        I * (((Real.log (β ^ 2 + (T - y₀) ^ 2) - Real.log (β ^ 2 + (-T - y₀) ^ 2)) / 2 : ℝ) : ℂ) := by
    intro T
    rw [intervalIntegral.integral_comp_sub_right (fun u : ℝ ↦ 1 / ((β : ℂ) + (u : ℂ) * I)) y₀,
      integral_inv_line hβ]
  simp_rw [heq]
  have harc : Tendsto (fun T : ℝ ↦ Real.arctan ((T - y₀) / β) - Real.arctan ((-T - y₀) / β))
      atTop (𝓝 (if 0 < β then Real.pi else -Real.pi)) := by
    have hA : Tendsto (fun T : ℝ ↦ T - y₀) atTop atTop := tendsto_atTop_add_const_right _ _ tendsto_id
    have hB : Tendsto (fun T : ℝ ↦ -T - y₀) atTop atBot :=
      tendsto_atBot_add_const_right _ _ tendsto_neg_atTop_atBot
    have at1 := Real.tendsto_arctan_atTop.mono_right (nhdsWithin_le_nhds (a := Real.pi / 2))
    have at2 := Real.tendsto_arctan_atBot.mono_right (nhdsWithin_le_nhds (a := -(Real.pi / 2)))
    split_ifs with h
    · have := (at1.comp (hA.atTop_div_const h)).sub (at2.comp (hB.atBot_div_const h))
      rw [show Real.pi / 2 - -(Real.pi / 2) = Real.pi by ring] at this
      exact this
    · have hn : β < 0 := lt_of_le_of_ne (not_lt.1 h) hβ
      have hB' : Tendsto (fun T : ℝ ↦ (-T - y₀) / β) atTop atTop := by
        simpa only [div_eq_mul_inv] using hB.atBot_mul_const_of_neg (inv_lt_zero.2 hn)
      have := (at2.comp (hA.atTop_div_const_of_neg hn)).sub (at1.comp hB')
      rw [show -(Real.pi / 2) - Real.pi / 2 = -Real.pi by ring] at this
      exact this
  have := ((continuous_ofReal.tendsto _).comp harc).sub
    (((continuous_ofReal.tendsto _).comp ((tendsto_log_ratio β y₀).div_const 2)).const_mul I)
  simpa using this

/-- On a path avoiding `s₀`, `∫ f(γ) = ∫ G(γ) + c ∫ 1/(γ - s₀)` when `f = G + c/(s - s₀)`. -/
theorem integral_path_split {f G : ℂ → ℂ} {s₀ c : ℂ} (hfG : ∀ s, s ≠ s₀ → f s = G s + c / (s - s₀))
    {γ : ℝ → ℂ} (hγ : Continuous γ) {l r : ℝ} (hGc : ContinuousOn (G ∘ γ) (uIcc l r))
    (hne : ∀ t ∈ uIcc l r, γ t ≠ s₀) :
    ∫ t in l..r, f (γ t) = (∫ t in l..r, G (γ t)) + c * ∫ t in l..r, 1 / (γ t - s₀) := by
  have hPc : ContinuousOn (fun t ↦ 1 / (γ t - s₀)) (uIcc l r) :=
    continuousOn_const.div (hγ.sub continuous_const).continuousOn
      fun t ht ↦ sub_ne_zero.2 (hne t ht)
  have h1 : IntervalIntegrable (fun t ↦ G (γ t)) volume l r := hGc.intervalIntegrable
  have h2 : IntervalIntegrable (fun t ↦ c * (1 / (γ t - s₀))) volume l r :=
    hPc.intervalIntegrable.const_mul c
  rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_add h1 h2]
  refine intervalIntegral.integral_congr fun t ht ↦ ?_
  simp only [hfG (γ t) (hne t ht), mul_one_div]

theorem tendsto_integral_horizontal {f : ℂ → ℂ} {a b : ℝ} (hab : a < b)
    (hdec : ∀ ε > 0, ∃ T₀ : ℝ, ∀ T ≥ T₀, ∀ σ ∈ Icc a b,
      ‖f (σ + T * I)‖ ≤ ε ∧ ‖f (σ + ((-T : ℝ) : ℂ) * I)‖ ≤ ε) :
    Tendsto (fun T : ℝ ↦ ∫ x in a..b, f (x + T * I)) atTop (𝓝 0) ∧
      Tendsto (fun T : ℝ ↦ ∫ x in a..b, f (x + ((-T : ℝ) : ℂ) * I)) atTop (𝓝 0) := by
  have hba : 0 < b - a := by linarith
  have hx' : ∀ x ∈ uIoc a b, x ∈ Icc a b := fun x hx ↦ by
    rw [uIoc_of_le hab.le] at hx; exact ⟨hx.1.le, hx.2⟩
  have hfin : ∀ ε > 0, ε / (2 * (b - a)) * |b - a| < ε := fun ε hε ↦ by
    rw [abs_of_pos hba]
    calc ε / (2 * (b - a)) * (b - a) = ε / 2 := by field_simp
      _ < ε := by linarith
  constructor
  · rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨T₀, hT₀⟩ := hdec (ε / (2 * (b - a))) (by positivity)
    refine ⟨T₀, fun T hT ↦ ?_⟩
    rw [dist_zero_right]
    exact lt_of_le_of_lt (intervalIntegral.norm_integral_le_of_norm_le_const (C := ε / (2 * (b - a)))
      fun x hx ↦ (hT₀ T hT x (hx' x hx)).1) (hfin ε hε)
  · rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨T₀, hT₀⟩ := hdec (ε / (2 * (b - a))) (by positivity)
    refine ⟨T₀, fun T hT ↦ ?_⟩
    rw [dist_zero_right]
    exact lt_of_le_of_lt (intervalIntegral.norm_integral_le_of_norm_le_const (C := ε / (2 * (b - a)))
      fun x hx ↦ (hT₀ T hT x (hx' x hx)).2) (hfin ε hε)

theorem tendsto_integral_horizontal_pole {a b : ℝ} (s₀ : ℂ) :
    Tendsto (fun T : ℝ ↦ ∫ x in a..b, 1 / ((x : ℂ) + T * I - s₀)) atTop (𝓝 0) ∧
      Tendsto (fun T : ℝ ↦ ∫ x in a..b, 1 / ((x : ℂ) + ((-T : ℝ) : ℂ) * I - s₀)) atTop (𝓝 0) := by
  have hlim : Tendsto (fun T : ℝ ↦ |b - a| / (T - |s₀.im|)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_right _ _ tendsto_id)
  have key : ∀ τ : ℝ, |s₀.im| < |τ| → ∀ x : ℝ,
      ‖1 / ((x : ℂ) + τ * I - s₀)‖ ≤ 1 / (|τ| - |s₀.im|) := by
    intro τ hτ x
    have hpos : 0 < |τ| - |s₀.im| := by linarith
    have him : |τ| - |s₀.im| ≤ ‖(x : ℂ) + τ * I - s₀‖ := by
      have h1 : ((x : ℂ) + τ * I - s₀).im = τ - s₀.im := by simp
      calc |τ| - |s₀.im| ≤ |τ - s₀.im| := abs_sub_abs_le_abs_sub _ _
        _ = |((x : ℂ) + τ * I - s₀).im| := by rw [h1]
        _ ≤ ‖(x : ℂ) + τ * I - s₀‖ := Complex.abs_im_le_norm _
    rw [norm_div, norm_one]
    exact one_div_le_one_div_of_le hpos him
  constructor
  · refine squeeze_zero_norm' ?_ hlim
    filter_upwards [eventually_gt_atTop (|s₀.im|)] with T hT
    have hT' : |s₀.im| < |T| := lt_of_lt_of_le hT (le_abs_self T)
    have hTT : |T| = T := abs_of_pos (lt_of_le_of_lt (abs_nonneg _) hT)
    refine (intervalIntegral.norm_integral_le_of_norm_le_const fun x _ ↦ key T hT' x).trans ?_
    rw [hTT]
    exact le_of_eq (by ring)
  · refine squeeze_zero_norm' ?_ hlim
    filter_upwards [eventually_gt_atTop (|s₀.im|)] with T hT
    have hT0 : 0 < T := lt_of_le_of_lt (abs_nonneg _) hT
    have hT' : |s₀.im| < |(-T)| := by rw [abs_neg, abs_of_pos hT0]; exact hT
    refine (intervalIntegral.norm_integral_le_of_norm_le_const fun x _ ↦ key (-T) hT' x).trans ?_
    rw [abs_neg, abs_of_pos hT0]
    exact le_of_eq (by ring)

/-- **Contour shift past a simple pole**: `∫ f(b + it) dt - ∫ f(a + it) dt = 2π c`. -/
theorem contour_shift {f G : ℂ → ℂ} {a b : ℝ} {s₀ c : ℂ} (ha : a < s₀.re) (hb : s₀.re < b)
    (hG : DifferentiableOn ℂ G (Icc a b ×ℂ univ))
    (hfG : ∀ s, s ≠ s₀ → f s = G s + c / (s - s₀))
    (hfa : Integrable fun t : ℝ ↦ f (a + t * I)) (hfb : Integrable fun t : ℝ ↦ f (b + t * I))
    (hdec : ∀ ε > 0, ∃ T₀ : ℝ, ∀ T ≥ T₀, ∀ σ ∈ Icc a b,
      ‖f (σ + T * I)‖ ≤ ε ∧ ‖f (σ + ((-T : ℝ) : ℂ) * I)‖ ≤ ε) :
    (∫ t : ℝ, f (b + t * I)) - ∫ t : ℝ, f (a + t * I) = 2 * Real.pi * c := by
  have hab : a < b := ha.trans hb
  have hGc : ContinuousOn G (Icc a b ×ℂ univ) := hG.continuousOn
  -- the four paths
  have hmem : ∀ x : ℝ, ∀ y : ℝ, x ∈ Icc a b → (x : ℂ) + y * I ∈ Icc a b ×ℂ univ := by
    intro x y hx
    simp [Complex.mem_reProdIm, hx]
  have hpathc : ∀ y : ℝ, Continuous fun x : ℝ ↦ (x : ℂ) + y * I := fun y ↦ by fun_prop
  have hpathv : ∀ x : ℝ, Continuous fun y : ℝ ↦ (x : ℂ) + y * I := fun x ↦ by fun_prop
  have hGh : ∀ y : ℝ, ContinuousOn (G ∘ fun x : ℝ ↦ (x : ℂ) + y * I) (uIcc a b) := fun y ↦
    hGc.comp (hpathc y).continuousOn fun x hx ↦ hmem x y (by rwa [uIcc_of_le hab.le] at hx)
  have hGv : ∀ x ∈ Icc a b, ∀ T : ℝ, ContinuousOn (G ∘ fun y : ℝ ↦ (x : ℂ) + y * I) (uIcc (-T) T) :=
    fun x hx T ↦ hGc.comp (hpathv x).continuousOn fun y _ ↦ hmem x y hx
  have hneh : ∀ y : ℝ, y ≠ s₀.im → ∀ x : ℝ, (x : ℂ) + y * I ≠ s₀ := fun y hy x h ↦
    hy (by rw [← h]; simp)
  have hnev : ∀ x : ℝ, x ≠ s₀.re → ∀ y : ℝ, (x : ℂ) + y * I ≠ s₀ := fun x hx y h ↦
    hx (by rw [← h]; simp)
  -- Cauchy's theorem on `[a, b] × [-T, T]`, rewritten in terms of `f`
  set J : ℝ → ℂ := fun T ↦ (∫ y in -T..T, f (b + y * I)) - ∫ y in -T..T, f (a + y * I)
  set Pv : ℝ → ℂ := fun T ↦ (∫ y in -T..T, 1 / ((b : ℂ) + y * I - s₀)) -
    ∫ y in -T..T, 1 / ((a : ℂ) + y * I - s₀)
  set Hf : ℝ → ℂ := fun T ↦ (∫ x in a..b, f (x + ((-T : ℝ) : ℂ) * I)) - ∫ x in a..b, f (x + T * I)
  set Hp : ℝ → ℂ := fun T ↦ (∫ x in a..b, 1 / ((x : ℂ) + ((-T : ℝ) : ℂ) * I - s₀)) -
    ∫ x in a..b, 1 / ((x : ℂ) + T * I - s₀)
  have hid : ∀ T : ℝ, |s₀.im| < T → I * J T = -Hf T + c * Hp T + I * (c * Pv T) := by
    intro T hT
    have hT0 : 0 < T := lt_of_le_of_lt (abs_nonneg _) hT
    have hy1 : (T : ℝ) ≠ s₀.im := fun h ↦ by
      have := le_abs_self s₀.im; linarith
    have hy2 : (-T : ℝ) ≠ s₀.im := fun h ↦ by
      have := neg_abs_le s₀.im; linarith
    have hC := integral_boundary_rect_eq_zero_of_differentiableOn G ⟨a, -T⟩ ⟨b, T⟩
      (hG.mono fun z hz ↦ by
        rw [Complex.mem_reProdIm] at hz ⊢
        refine ⟨?_, trivial⟩
        simpa [uIcc_of_le hab.le] using hz.1)
    simp only [smul_eq_mul] at hC
    have e1 := integral_path_split hfG (hpathc (-T)) (hGh (-T)) fun x _ ↦ hneh _ hy2 x
    have e2 := integral_path_split hfG (hpathc T) (hGh T) fun x _ ↦ hneh _ hy1 x
    have e3 := integral_path_split hfG (hpathv b) (hGv b ⟨hab.le, le_rfl⟩ T) fun y _ ↦ hnev _ hb.ne' y
    have e4 := integral_path_split hfG (hpathv a) (hGv a ⟨le_rfl, hab.le⟩ T) fun y _ ↦ hnev _ ha.ne y
    simp only [J, Hf, Hp, Pv]
    rw [e1, e2, e3, e4]
    linear_combination hC
  -- the limits
  have hJ : Tendsto J atTop (𝓝 ((∫ t : ℝ, f (b + t * I)) - ∫ t : ℝ, f (a + t * I))) :=
    (intervalIntegral_tendsto_integral hfb tendsto_neg_atTop_atBot tendsto_id).sub
      (intervalIntegral_tendsto_integral hfa tendsto_neg_atTop_atBot tendsto_id)
  have hHf : Tendsto Hf atTop (𝓝 0) := by
    have h := tendsto_integral_horizontal hab hdec
    have h' := h.2.sub h.1
    rw [sub_zero] at h'
    exact h'
  have hHp : Tendsto Hp atTop (𝓝 0) := by
    have h := tendsto_integral_horizontal_pole (a := a) (b := b) s₀
    have h' := h.2.sub h.1
    rw [sub_zero] at h'
    exact h'
  have hline : ∀ x : ℝ, x ≠ s₀.re → Tendsto (fun T : ℝ ↦ ∫ y in -T..T, 1 / ((x : ℂ) + y * I - s₀))
      atTop (𝓝 (((if 0 < x - s₀.re then Real.pi else -Real.pi : ℝ)) : ℂ)) := by
    intro x hx
    have := tendsto_integral_inv_line (sub_ne_zero.2 hx) s₀.im
    refine this.congr fun T ↦ intervalIntegral.integral_congr fun y _ ↦ ?_
    congr 1
    apply Complex.ext <;> simp
  have hPv : Tendsto Pv atTop (𝓝 ((Real.pi : ℂ) - (-Real.pi : ℝ))) := by
    have h1 := hline b hb.ne'
    have h2 := hline a ha.ne
    rw [if_pos (by linarith)] at h1
    rw [if_neg (by linarith)] at h2
    exact h1.sub h2
  have hR := ((hHf.neg.add (hHp.const_mul c)).add ((hPv.const_mul c).const_mul I))
  have hL := hJ.const_mul I
  have hev : (fun T ↦ I * J T) =ᶠ[atTop] fun T ↦ -Hf T + c * Hp T + I * (c * Pv T) := by
    filter_upwards [eventually_gt_atTop (|s₀.im|)] with T hT using hid T hT
  have huniq := tendsto_nhds_unique (hL.congr' hev) hR
  have hI : I ≠ 0 := I_ne_zero
  have : I * ((∫ t : ℝ, f (b + t * I)) - ∫ t : ℝ, f (a + t * I)) = I * (2 * Real.pi * c) := by
    rw [huniq]
    push_cast
    ring
  exact mul_left_cancel₀ hI this

end Young.Hybrid
