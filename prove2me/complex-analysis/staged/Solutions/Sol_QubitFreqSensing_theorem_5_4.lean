import Mathlib
import Theorems.Thm_Complex_circleIntegral_mul_deriv_div_sub_eq_sum_analyticOrderNatAt

open Complex Metric Set Filter Topology
open scoped Real

namespace ComplexAnalysisExtra

/-- **Rouché's theorem** on a disc, counting zeros with multiplicity: if `f` and `g` are analytic
on a neighbourhood of the closed disc `|z - z₀| ≤ r` and `|g| < |f|` on the circle `|z - z₀| = r`,
then `f` and `f + g` have the same number of zeros in the open disc. -/
theorem rouche {f g : ℂ → ℂ} {z₀ : ℂ} {r : ℝ} (hr : 0 < r)
    (hf : AnalyticOnNhd ℂ f (closedBall z₀ r)) (hg : AnalyticOnNhd ℂ g (closedBall z₀ r))
    (hlt : ∀ z ∈ sphere z₀ r, ‖g z‖ < ‖f z‖) :
    ∑ᶠ z ∈ ball z₀ r, analyticOrderNatAt f z = ∑ᶠ z ∈ ball z₀ r, analyticOrderNatAt (f + g) z := by
  set H : ℝ → ℂ → ℂ := fun s z => f z + (s : ℂ) * g z with hH
  have hne : ∀ s ∈ Icc (0 : ℝ) 1, ∀ z ∈ sphere z₀ r, H s z ≠ 0 := by
    intro s hs z hz h0
    have e : f z = -((s : ℂ) * g z) := by linear_combination h0
    have : ‖f z‖ ≤ ‖g z‖ := by
      rw [e, norm_neg, norm_mul, Complex.norm_real, Real.norm_of_nonneg hs.1]
      nlinarith [hs.2, norm_nonneg (g z)]
    linarith [hlt z hz]
  have hHa : ∀ s, AnalyticOnNhd ℂ (H s) (closedBall z₀ r) := fun s z hz =>
    (hf z hz).add (analyticAt_const.mul (hg z hz))
  set N : ℝ → ℕ := fun s => ∑ᶠ z ∈ ball z₀ r, analyticOrderNatAt (H s) z with hN
  -- the argument principle for each `H s`
  have hI : ∀ s ∈ Icc (0 : ℝ) 1,
      (∮ z in C(z₀, r), deriv (H s) z / H s z) = 2 * π * I * (N s : ℂ) := by
    intro s hs
    obtain ⟨Z, hZ, hint⟩ := Complex.circleIntegral_mul_deriv_div_sub_eq_sum_analyticOrderNatAt
      (G := fun _ => 1) (t := 0) hr (hHa s) (fun z _ => analyticAt_const) (hne s hs)
    simp only [one_mul, mul_one, sub_zero] at hint
    rw [hint]
    have : N s = ∑ a ∈ Z, analyticOrderNatAt (H s) a := by
      apply finsum_mem_eq_sum_of_inter_support_eq
      ext a
      simp only [mem_inter_iff, Function.mem_support, Finset.mem_coe, hZ]
      constructor
      · rintro ⟨ha, hord⟩
        refine ⟨⟨ha, ?_⟩, hord⟩
        by_contra h
        apply hord
        simp [analyticOrderNatAt, analyticOrderAt_eq_zero.2 (Or.inr h)]
      · tauto
    rw [this]
    push_cast
    rfl
  -- continuity of the integral in the parameter (clamped to `[0, 1]`)
  set c : ℝ → ℝ := fun s => (projIcc 0 1 zero_le_one s : ℝ) with hc
  have hcc : Continuous c := continuous_subtype_val.comp continuous_projIcc
  have hcI : ∀ s, c s ∈ Icc (0 : ℝ) 1 := fun s => (projIcc 0 1 zero_le_one s).2
  set cm : ℝ → ℂ := circleMap z₀ r with hcm
  have hcm_mem : ∀ θ, cm θ ∈ closedBall z₀ r := fun θ =>
    sphere_subset_closedBall (circleMap_mem_sphere z₀ hr.le θ)
  have hD : ∀ u : ℝ, ∀ w ∈ closedBall z₀ r, deriv (H u) w = deriv f w + u * deriv g w :=
    fun u w hw => ((hf w hw).differentiableAt.hasDerivAt.add
      ((hg w hw).differentiableAt.hasDerivAt.const_mul _)).deriv
  have hcont_f : Continuous (fun θ => f (cm θ)) := continuous_iff_continuousAt.2 fun θ =>
    (hf _ (hcm_mem θ)).continuousAt.comp (continuous_circleMap z₀ r).continuousAt
  have hcont_g : Continuous (fun θ => g (cm θ)) := continuous_iff_continuousAt.2 fun θ =>
    (hg _ (hcm_mem θ)).continuousAt.comp (continuous_circleMap z₀ r).continuousAt
  have hcont_f' : Continuous (fun θ => deriv f (cm θ)) := continuous_iff_continuousAt.2 fun θ =>
    (hf _ (hcm_mem θ)).deriv.continuousAt.comp (continuous_circleMap z₀ r).continuousAt
  have hcont_g' : Continuous (fun θ => deriv g (cm θ)) := continuous_iff_continuousAt.2 fun θ =>
    (hg _ (hcm_mem θ)).deriv.continuousAt.comp (continuous_circleMap z₀ r).continuousAt
  set J : ℝ → ℂ := fun s => ∮ z in C(z₀, r), deriv (H (c s)) z / H (c s) z with hJ
  have hJc : Continuous J := by
    have key : J = fun s => ∫ θ in (0 : ℝ)..2 * π, (circleMap 0 r θ * I) •
        ((deriv f (cm θ) + (c s : ℂ) * deriv g (cm θ)) / (f (cm θ) + (c s : ℂ) * g (cm θ))) := by
      funext s
      simp only [hJ, circleIntegral, deriv_circleMap]
      refine intervalIntegral.integral_congr fun θ _ => ?_
      have h := hD (c s) (cm θ) (hcm_mem θ)
      simp only [hcm] at h ⊢
      rw [h]
    rw [key]
    apply intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    have hden : ∀ p : ℝ × ℝ, f (cm p.2) + (c p.1 : ℂ) * g (cm p.2) ≠ 0 := fun p =>
      hne (c p.1) (hcI p.1) (cm p.2) (circleMap_mem_sphere z₀ hr.le p.2)
    have hcC : Continuous fun p : ℝ × ℝ => (c p.1 : ℂ) :=
      continuous_ofReal.comp (hcc.comp continuous_fst)
    refine ((continuous_circleMap 0 r).comp continuous_snd).mul continuous_const |>.smul ?_
    exact ((hcont_f'.comp continuous_snd).add (hcC.mul (hcont_g'.comp continuous_snd))).div
      ((hcont_f.comp continuous_snd).add (hcC.mul (hcont_g.comp continuous_snd))) hden
  -- the count is continuous on `[0, 1]`, hence constant
  have hNc : ContinuousOn (fun s => (N s : ℝ)) (Icc 0 1) := by
    have hM : Continuous fun s => (J s / (2 * π * I)).re :=
      continuous_re.comp (hJc.div_const _)
    refine hM.continuousOn.congr fun s hs => ?_
    have hcs : c s = s := by simp [hc, projIcc_of_mem _ hs]
    have h2 : (2 * π * I : ℂ) ≠ 0 := by simp [Real.pi_ne_zero, I_ne_zero]
    simp only [hJ, hcs, hI s hs, mul_div_cancel_left₀ _ h2, natCast_re]
  have hN' : ContinuousOn N (Icc 0 1) :=
    Nat.isClosedEmbedding_coe_real.isInducing.continuousOn_iff.2 hNc
  have h01 := isPreconnected_Icc.constant hN' (left_mem_Icc.2 zero_le_one)
    (right_mem_Icc.2 zero_le_one)
  have e0 : H 0 = f := by funext z; simp [hH]
  have e1 : H 1 = f + g := by funext z; simp [hH]
  simpa only [hN, e0, e1] using h01

end ComplexAnalysisExtra

theorem solution (f g : ℂ → ℂ) (r : ℝ) (hr : 0 < r)
    (hf : AnalyticOnNhd ℂ f (Metric.closedBall 0 r))
    (hg : AnalyticOnNhd ℂ g (Metric.closedBall 0 r))
    (hlt : ∀ z : ℂ, ‖z‖ = r → ‖g z‖ < ‖f z‖) :
    (∑ᶠ z ∈ Metric.ball (0 : ℂ) r, analyticOrderNatAt f z) =
      ∑ᶠ z ∈ Metric.ball (0 : ℂ) r, analyticOrderNatAt (f + g) z :=
  ComplexAnalysisExtra.rouche hr hf hg fun z hz => hlt z (mem_sphere_zero_iff_norm.1 hz)
