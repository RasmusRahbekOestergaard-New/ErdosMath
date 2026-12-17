/-
Copyright 2026 Rasmus Rahbek Østergaard and contributors. Licensed under the Apache License 2.0.
-/
import Young.Hybrid.Gaussian

/-!
# The Gaussian-log weight and its Mellin inversion (Theorem 1.5, stage A3)

`w(x) = c·exp(-(log x)²)` with `c = exp((log 2)²)`, so `w ≥ 1` on `[1/2, 1]` (`one_le_lgw`).
Its Mellin transform is `w̃(s) = c√π·exp(s²/4)`, with `|w̃(σ + it)| = c√π·exp((σ² - t²)/4)`
(`norm_gwM`), and Mellin inversion holds on every vertical line (`lgw_inversion`):
`w(y) = (1/2π) ∫ w̃(σ + it) y^{-(σ + it)} dt` for `y > 0`. The proof is a Gaussian integral
(`integral_kernel_exp`) after `y = e^v`. Summing over `n` with `Σ |a_n| n^{-σ} < ∞` gives
`Σ a_n w(n/X) = (1/2π) ∫ w̃(σ + it) X^{σ + it} Σ a_n n^{-(σ + it)} dt` (`lgw_sum_inversion`).
-/

open Complex MeasureTheory

namespace Young.Hybrid

/-- `c = exp((log 2)²)`. -/
noncomputable def gwC : ℝ := Real.exp (Real.log 2 ^ 2)

/-- The weight `w(x) = c·exp(-(log x)²)`. -/
noncomputable def lgw (x : ℝ) : ℝ := gwC * Real.exp (-(Real.log x ^ 2))

/-- Its Mellin transform `w̃(s) = c√π·exp(s²/4)`. -/
noncomputable def gwM (s : ℂ) : ℂ := gwC * Real.sqrt Real.pi * cexp (s ^ 2 / 4)

theorem gwC_pos : 0 < gwC := Real.exp_pos _

theorem lgw_pos (x : ℝ) : 0 < lgw x := mul_pos gwC_pos (Real.exp_pos _)

theorem lgw_le (x : ℝ) : lgw x ≤ gwC := by
  unfold lgw
  have : Real.exp (-(Real.log x ^ 2)) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg (Real.log x)])
  nlinarith [gwC_pos]

theorem one_le_lgw {x : ℝ} (h1 : 1 / 2 ≤ x) (h2 : x ≤ 1) : 1 ≤ lgw x := by
  unfold lgw gwC
  rw [← Real.exp_add]
  have hx : 0 < x := by linarith
  have hl1 : Real.log x ≤ 0 := Real.log_nonpos hx.le h2
  have hl2 : -Real.log 2 ≤ Real.log x := by
    rw [← Real.log_inv, show (2 : ℝ)⁻¹ = 1 / 2 by norm_num]
    exact Real.log_le_log (by norm_num) h1
  have hl0 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  exact Real.one_le_exp_iff.mpr (by nlinarith)

theorem norm_gwM (σ t : ℝ) :
    ‖gwM (σ + t * I)‖ = gwC * Real.sqrt Real.pi * Real.exp ((σ ^ 2 - t ^ 2) / 4) := by
  unfold gwM
  rw [norm_mul, norm_mul, Complex.norm_exp, Complex.norm_real, Complex.norm_real,
    Real.norm_of_nonneg gwC_pos.le, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
  congr 2
  simp [sq]

theorem integrable_gwM_line (σ : ℝ) : Integrable fun t : ℝ ↦ gwM (σ + t * I) := by
  have hT : (0 : ℝ) < 2 * Real.sqrt Real.pi := by positivity
  have hg : Integrable fun t : ℝ ↦ Real.exp (-(1 / 4) * t ^ 2) :=
    integrable_exp_neg_mul_sq (by norm_num)
  refine (hg.const_mul (gwC * Real.sqrt Real.pi * Real.exp (σ ^ 2 / 4))).mono' ?_
    (Filter.Eventually.of_forall fun t ↦ ?_)
  · exact (by unfold gwM; fun_prop : Continuous fun t : ℝ ↦ gwM (σ + t * I)).aestronglyMeasurable
  · rw [norm_gwM, mul_assoc (gwC * Real.sqrt Real.pi), ← Real.exp_add]
    apply le_of_eq; congr 2; ring

/-- **Mellin inversion for the Gaussian-log weight**: for `y > 0` and every `σ`,
`w(y) = (1/2π) ∫ w̃(σ + it) y^{-(σ + it)} dt`. -/
theorem lgw_inversion {y : ℝ} (hy : 0 < y) (σ : ℝ) :
    (lgw y : ℂ) = 1 / (2 * Real.pi) * ∫ t : ℝ, gwM (σ + t * I) * (y : ℂ) ^ (-(σ + t * I)) := by
  set v := Real.log y
  set T := 2 * Real.sqrt Real.pi with hTdef
  have hT : 0 < T := by positivity
  have hπT : Real.pi / T ^ 2 = 1 / 4 := by
    rw [hTdef, mul_pow, Real.sq_sqrt Real.pi_pos.le]; field_simp; ring
  set u := σ / 2 - v
  set K : ℂ := gwC * Real.sqrt Real.pi * cexp ((σ ^ 2 / 4 - σ * v : ℝ))
  have hpt : ∀ t : ℝ, gwM (σ + t * I) * (y : ℂ) ^ (-(σ + t * I)) =
      K * cexp (-((Real.pi / T ^ 2 : ℝ) : ℂ) * t ^ 2 + (u * I) * t + 0) := by
    intro t
    have hy0 : (y : ℂ) ≠ 0 := ofReal_ne_zero.mpr hy.ne'
    rw [cpow_def_of_ne_zero hy0, ← ofReal_log hy.le, hπT]
    simp only [gwM, K]
    rw [mul_assoc, mul_assoc (_ * _) (cexp _), ← Complex.exp_add, ← Complex.exp_add]
    congr 2
    simp only [u, v]
    push_cast
    ring_nf
    rw [I_sq]
    ring
  simp_rw [hpt]
  rw [integral_const_mul, integral_kernel_exp hT u]
  have hu : ((T ^ 2 * u ^ 2 / (4 * Real.pi) : ℝ) : ℂ) = ((u ^ 2 : ℝ) : ℂ) := by
    congr 1; rw [hTdef, mul_pow, Real.sq_sqrt Real.pi_pos.le]; field_simp; ring
  rw [hu]
  simp only [lgw, K, u, v]
  have hs : (Real.sqrt Real.pi : ℂ) * (Real.sqrt Real.pi : ℂ) = Real.pi := by
    rw [← ofReal_mul, Real.mul_self_sqrt Real.pi_pos.le]
  have hπ : (Real.pi : ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero
  rw [hTdef]
  push_cast
  have e : cexp ((σ : ℂ) ^ 2 / 4 - σ * (Real.log y : ℂ)) *
      cexp (-((σ : ℂ) / 2 - (Real.log y : ℂ)) ^ 2) = cexp (-((Real.log y : ℂ) ^ 2)) := by
    rw [← Complex.exp_add]; congr 1; ring
  calc (gwC : ℂ) * cexp (-((Real.log y : ℂ) ^ 2))
      = 1 / (2 * Real.pi) * ((gwC : ℂ) * ((Real.sqrt Real.pi : ℂ) * (Real.sqrt Real.pi : ℂ)) * 2 *
          (cexp ((σ : ℂ) ^ 2 / 4 - σ * (Real.log y : ℂ)) *
            cexp (-((σ : ℂ) / 2 - (Real.log y : ℂ)) ^ 2))) := by
        rw [hs, e]; field_simp
    _ = _ := by ring

theorem cpow_div_eq {x X : ℝ} (hx : 0 < x) (hX : 0 < X) (s : ℂ) :
    ((x / X : ℝ) : ℂ) ^ (-s) = (X : ℂ) ^ s * (x : ℂ) ^ (-s) := by
  rw [cpow_def_of_ne_zero (ofReal_ne_zero.mpr (div_pos hx hX).ne'),
    cpow_def_of_ne_zero (ofReal_ne_zero.mpr hX.ne'), cpow_def_of_ne_zero (ofReal_ne_zero.mpr hx.ne'),
    ← Complex.exp_add, ← ofReal_log (div_pos hx hX).le, ← ofReal_log hX.le, ← ofReal_log hx.le,
    Real.log_div hx.ne' hX.ne']
  congr 1; push_cast; ring

/-- **Mellin inversion for series**: if `Σ |a_i| m_i^{-σ} < ∞` (all `m_i > 0`) and `X > 0`, then
`Σ a_i w(m_i/X) = (1/2π) ∫ w̃(σ + it) X^{σ + it} Σ a_i m_i^{-(σ + it)} dt`. -/
theorem lgw_sum_inversion {ι : Type*} [Countable ι] (a : ι → ℂ) (m : ι → ℝ) (hm : ∀ i, 0 < m i)
    {X σ : ℝ} (hX : 0 < X) (hs : Summable fun i ↦ ‖a i‖ * m i ^ (-σ)) :
    ∑' i, a i * lgw (m i / X) = 1 / (2 * Real.pi) *
      ∫ t : ℝ, gwM (σ + t * I) * (X : ℂ) ^ (σ + t * I) *
        ∑' i, a i * (m i : ℂ) ^ (-(σ + t * I)) := by
  set F : ι → ℝ → ℂ := fun i t ↦
    gwM (σ + t * I) * (X : ℂ) ^ (σ + t * I) * (a i * (m i : ℂ) ^ (-(σ + t * I)))
  have hF : ∀ i, a i * lgw (m i / X) = 1 / (2 * Real.pi) * ∫ t, F i t := by
    intro i
    rw [lgw_inversion (div_pos (hm i) hX) σ, ← integral_const_mul, ← integral_const_mul,
      ← integral_const_mul]
    congr 1; ext t
    simp only [F]
    rw [cpow_div_eq (hm i) hX]
    ring
  have hnorm : ∀ i t, ‖F i t‖ = (X ^ σ * (‖a i‖ * m i ^ (-σ))) * ‖gwM (σ + t * I)‖ := by
    intro i t
    simp only [F, norm_mul]
    rw [Complex.norm_cpow_eq_rpow_re_of_pos hX, Complex.norm_cpow_eq_rpow_re_of_pos (hm i)]
    simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one, sub_self,
      add_zero, neg_re]
    ring
  have hG := integrable_gwM_line σ
  have hint : ∀ i, Integrable (F i) := by
    intro i
    refine (hG.norm.const_mul (X ^ σ * (‖a i‖ * m i ^ (-σ)))).mono' ?_
      (Filter.Eventually.of_forall fun t ↦ le_of_eq (hnorm i t))
    have hc : Continuous (F i) := by
      simp only [F]
      refine ((by unfold gwM; fun_prop : Continuous fun t : ℝ ↦ gwM (σ + t * I)).mul ?_).mul ?_
      · exact continuous_const.cpow (by fun_prop) fun _ ↦ Or.inl (by simpa using hX)
      · exact continuous_const.mul (continuous_const.cpow (by fun_prop)
          fun _ ↦ Or.inl (by simpa using hm i))
    exact hc.aestronglyMeasurable
  have hsum : Summable fun i ↦ ∫ t, ‖F i t‖ := by
    simp_rw [hnorm, integral_const_mul]
    exact ((hs.mul_left (X ^ σ)).mul_right _)
  rw [tsum_congr hF, tsum_mul_left, integral_tsum_of_summable_integral_norm hint hsum]
  congr 1
  congr 1; ext t
  simp only [F]
  rw [tsum_mul_left]

end Young.Hybrid
