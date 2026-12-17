/-
Copyright 2026 Rasmus Rahbek Østergaard and contributors. Licensed under the Apache License 2.0.
-/
import Mathlib

/-!
# Gauss's limit for the digamma function (Theorem 1.5, stage A1)

Mathlib has Euler's limit `GammaSeq s n → Γ(s)` pointwise. On a vertical strip `a ≤ Re s ≤ b`
with `a > 0` the convergence is uniform, because the error is bounded by the real integral
`∫ |1_{x ≤ n}(1 - x/n)^n - e^{-x}| (x^{a-1} + x^{b-1}) dx` (`norm_GammaSeq_sub_Gamma_le`).
So the derivatives converge too (Weierstrass), and taking logarithmic derivatives gives

* `tendsto_digamma`: `log n - ∑_{j ≤ n} 1/(s + j) → ψ(s)` for `Re s > 0`.
-/

open Filter Topology MeasureTheory Set

namespace Young.Hybrid

/-- The kernel `1_{0 < x ≤ n} (1 - x/n)^n` of `GammaSeq`. -/
noncomputable def gsKer (n : ℕ) (x : ℝ) : ℝ :=
  indicator (Ioc 0 (n : ℝ)) (fun x : ℝ ↦ (1 - x / n) ^ n) x

theorem gsKer_nonneg (n : ℕ) {x : ℝ} : 0 ≤ gsKer n x := by
  unfold gsKer
  by_cases hx : x ∈ Ioc 0 (n : ℝ)
  · rw [indicator_of_mem hx]
    exact pow_nonneg (sub_nonneg.mpr (div_le_one_of_le₀ hx.2 (by positivity))) _
  · rw [indicator_of_notMem hx]

theorem gsKer_le (n : ℕ) {x : ℝ} (hx : 0 < x) : gsKer n x ≤ Real.exp (-x) := by
  unfold gsKer
  by_cases hxn : x ∈ Ioc 0 (n : ℝ)
  · rw [indicator_of_mem hxn]
    exact Real.one_sub_div_pow_le_exp_neg hxn.2
  · rw [indicator_of_notMem hxn]; positivity

theorem gsKer_tendsto {x : ℝ} (hx : 0 < x) :
    Tendsto (fun n ↦ gsKer n x) atTop (𝓝 (Real.exp (-x))) := by
  apply Tendsto.congr'
  · show ∀ᶠ n : ℕ in atTop, (1 - x / n) ^ n = gsKer n x
    filter_upwards [eventually_ge_atTop ⌈x⌉₊] with n hn
    rw [Nat.ceil_le] at hn
    unfold gsKer
    rw [indicator_of_mem (show x ∈ Ioc 0 (n : ℝ) from ⟨hx, hn⟩)]
  · convert Real.tendsto_one_add_div_pow_exp (-x) using 1
    ext1 n
    rw [neg_div, ← sub_eq_add_neg]

theorem measurable_gsKer (n : ℕ) : Measurable (gsKer n) :=
  (by fun_prop : Measurable fun x : ℝ ↦ (1 - x / n) ^ n).indicator measurableSet_Ioc

theorem GammaSeq_eq_integral_gsKer {s : ℂ} (hs : 0 < s.re) {n : ℕ} (hn : n ≠ 0) :
    Complex.GammaSeq s n = ∫ x in Ioi (0 : ℝ), (gsKer n x : ℂ) * (x : ℂ) ^ (s - 1) := by
  rw [Complex.GammaSeq_eq_approx_Gamma_integral hs hn]
  have : ∀ x : ℝ, (gsKer n x : ℂ) * (x : ℂ) ^ (s - 1) =
      indicator (Ioc 0 (n : ℝ)) (fun x : ℝ ↦ ((1 - x / n) ^ n : ℝ) * (x : ℂ) ^ (s - 1)) x := by
    intro x
    unfold gsKer
    by_cases hx : x ∈ Ioc 0 (n : ℝ)
    · rw [indicator_of_mem hx, indicator_of_mem hx]
    · rw [indicator_of_notMem hx, indicator_of_notMem hx]; simp
  simp_rw [this]
  rw [MeasureTheory.integral_indicator measurableSet_Ioc,
    Measure.restrict_restrict_of_subset Ioc_subset_Ioi_self,
    intervalIntegral.integral_of_le (by positivity : (0 : ℝ) ≤ n)]

/-- `x^{c-1} ≤ x^{a-1} + x^{b-1}` for `x > 0` and `a ≤ c ≤ b`. -/
theorem rpow_le_rpow_add_rpow {x a b c : ℝ} (hx : 0 < x) (hac : a ≤ c) (hcb : c ≤ b) :
    x ^ (c - 1) ≤ x ^ (a - 1) + x ^ (b - 1) := by
  rcases le_or_gt x 1 with h1 | h1
  · have := Real.rpow_le_rpow_of_exponent_ge hx h1 (by linarith : a - 1 ≤ c - 1)
    linarith [Real.rpow_nonneg hx.le (b - 1)]
  · have := Real.rpow_le_rpow_of_exponent_le h1.le (by linarith : c - 1 ≤ b - 1)
    linarith [Real.rpow_nonneg hx.le (a - 1)]

/-- The dominating function on a strip. -/
noncomputable def gsDom (a b : ℝ) (x : ℝ) : ℝ := Real.exp (-x) * (x ^ (a - 1) + x ^ (b - 1))

theorem integrableOn_gsDom {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    IntegrableOn (gsDom a b) (Ioi 0) := by
  unfold gsDom
  simp_rw [mul_add]
  exact (Real.GammaIntegral_convergent ha).add (Real.GammaIntegral_convergent hb)

/-- The real error integral. -/
noncomputable def gsErr (a b : ℝ) (n : ℕ) : ℝ :=
  ∫ x in Ioi (0 : ℝ), |gsKer n x - Real.exp (-x)| * (x ^ (a - 1) + x ^ (b - 1))

theorem abs_gsKer_sub_le (n : ℕ) {x : ℝ} (hx : 0 < x) :
    |gsKer n x - Real.exp (-x)| ≤ Real.exp (-x) := by
  rw [abs_le]
  constructor <;> linarith [gsKer_nonneg n (x := x), gsKer_le n hx, Real.exp_pos (-x)]

theorem tendsto_gsErr {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    Tendsto (gsErr a b) atTop (𝓝 0) := by
  have h0 : (0 : ℝ) = ∫ x in Ioi (0 : ℝ), (0 : ℝ) := by simp
  rw [h0]
  refine tendsto_integral_of_dominated_convergence (gsDom a b) (fun n ↦ ?_)
    (integrableOn_gsDom ha hb) (fun n ↦ ?_) ?_
  · exact ((((measurable_gsKer n).sub (by fun_prop)).abs).mul (by fun_prop)).aestronglyMeasurable
  · rw [ae_restrict_iff' measurableSet_Ioi]
    filter_upwards with x hx
    have hx' : (0 : ℝ) < x := hx
    have h1 := Real.rpow_nonneg hx'.le (a - 1)
    have h2 := Real.rpow_nonneg hx'.le (b - 1)
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (abs_nonneg _) (by linarith))]
    unfold gsDom
    exact mul_le_mul_of_nonneg_right (abs_gsKer_sub_le n hx) (by
      have := Real.rpow_nonneg (le_of_lt hx) (a - 1)
      have := Real.rpow_nonneg (le_of_lt hx) (b - 1)
      positivity)
  · rw [ae_restrict_iff' measurableSet_Ioi]
    filter_upwards with x hx
    have h := ((gsKer_tendsto hx).sub_const (Real.exp (-x))).abs.mul_const
      (x ^ (a - 1) + x ^ (b - 1))
    simpa using h

theorem norm_GammaSeq_sub_Gamma_le {a b : ℝ} (ha : 0 < a) {s : ℂ} (has : a ≤ s.re)
    (hsb : s.re ≤ b) {n : ℕ} (hn : n ≠ 0) :
    ‖Complex.GammaSeq s n - Complex.Gamma s‖ ≤ gsErr a b n := by
  have hs : 0 < s.re := ha.trans_le has
  have hb : 0 < b := hs.trans_le hsb
  rw [GammaSeq_eq_integral_gsKer hs hn, Complex.Gamma_eq_integral hs, Complex.GammaIntegral]
  have hI2 := Complex.GammaIntegral_convergent hs
  have hI1 : IntegrableOn (fun x : ℝ ↦ (gsKer n x : ℂ) * (x : ℂ) ^ (s - 1)) (Ioi 0) := by
    refine Integrable.mono' hI2.norm ?_ ?_
    · exact ((Complex.measurable_ofReal.comp (measurable_gsKer n)).mul
        (by fun_prop)).aestronglyMeasurable
    · rw [ae_restrict_iff' measurableSet_Ioi]
      filter_upwards with x hx
      rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
        Real.norm_eq_abs, abs_of_nonneg (gsKer_nonneg n), abs_of_pos (Real.exp_pos _)]
      exact mul_le_mul_of_nonneg_right (gsKer_le n hx) (norm_nonneg _)
  rw [← integral_sub hI1 hI2]
  unfold gsErr
  refine norm_integral_le_of_norm_le ?_ ?_
  · refine Integrable.mono' (integrableOn_gsDom ha hb) ?_ ?_
    · exact ((((measurable_gsKer n).sub (by fun_prop)).abs).mul
        (by fun_prop)).aestronglyMeasurable
    · rw [ae_restrict_iff' measurableSet_Ioi]
      filter_upwards with x hx
      rw [Real.norm_eq_abs, abs_of_nonneg (by
        have := Real.rpow_nonneg (le_of_lt hx) (a - 1)
        have := Real.rpow_nonneg (le_of_lt hx) (b - 1)
        positivity)]
      unfold gsDom
      exact mul_le_mul_of_nonneg_right (abs_gsKer_sub_le n hx) (by
        have := Real.rpow_nonneg (le_of_lt hx) (a - 1)
        have := Real.rpow_nonneg (le_of_lt hx) (b - 1)
        positivity)
  · rw [ae_restrict_iff' measurableSet_Ioi]
    filter_upwards with x hx
    rw [← sub_mul, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hx, Complex.sub_re,
      Complex.one_re, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (rpow_le_rpow_add_rpow hx has hsb) (abs_nonneg _)

/-- Euler's limit is locally uniform on `Re s > 0`. -/
theorem tendstoLocallyUniformlyOn_GammaSeq :
    TendstoLocallyUniformlyOn (fun n s ↦ Complex.GammaSeq s n) Complex.Gamma atTop
      {s : ℂ | 0 < s.re} := by
  rw [Metric.tendstoLocallyUniformlyOn_iff]
  intro ε hε x hx
  have hx' : 0 < x.re := hx
  set a := x.re / 2
  set b := x.re + 1
  have ha : 0 < a := by positivity
  have hb : 0 < b := by positivity
  refine ⟨{s : ℂ | a < s.re ∧ s.re < b}, ?_, ?_⟩
  · refine mem_nhdsWithin_of_mem_nhds (IsOpen.mem_nhds ?_ ⟨by simp only [a]; linarith,
      by simp only [b]; linarith⟩)
    exact (isOpen_lt continuous_const Complex.continuous_re).inter
      (isOpen_lt Complex.continuous_re continuous_const)
  · filter_upwards [(tendsto_gsErr ha hb).eventually (gt_mem_nhds hε),
      eventually_ne_atTop 0] with n hn hn0 y hy
    rw [dist_comm, dist_eq_norm]
    exact (norm_GammaSeq_sub_Gamma_le ha hy.1.le hy.2.le hn0).trans_lt hn

theorem differentiableOn_GammaSeq {n : ℕ} (hn : n ≠ 0) :
    DifferentiableOn ℂ (fun s ↦ Complex.GammaSeq s n) {s : ℂ | 0 < s.re} := by
  intro s hs
  have hs' : 0 < s.re := hs
  unfold Complex.GammaSeq
  refine DifferentiableAt.differentiableWithinAt ?_
  refine DifferentiableAt.div ?_ ?_ ?_
  · refine DifferentiableAt.mul_const ?_ _
    exact (differentiableAt_id.const_cpow (Or.inl (Nat.cast_ne_zero.mpr hn)))
  · exact DifferentiableAt.fun_finsetProd fun j _ ↦ differentiableAt_id.add_const _
  · rw [Finset.prod_ne_zero_iff]
    intro j _ h
    have := congrArg Complex.re h
    simp at this
    linarith [(Nat.cast_nonneg j : (0 : ℝ) ≤ j)]

theorem logDeriv_GammaSeq {n : ℕ} (hn : n ≠ 0) {s : ℂ} (hs : 0 < s.re) :
    logDeriv (fun s ↦ Complex.GammaSeq s n) s =
      Complex.log n - ∑ j ∈ Finset.range (n + 1), 1 / (s + j) := by
  have hn' : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn
  have hj : ∀ j ∈ Finset.range (n + 1), s + (j : ℂ) ≠ 0 := by
    intro j _ h
    have := congrArg Complex.re h
    simp at this
    linarith [(Nat.cast_nonneg j : (0 : ℝ) ≤ j)]
  have hP : ∏ j ∈ Finset.range (n + 1), (s + (j : ℂ)) ≠ 0 := Finset.prod_ne_zero_iff.mpr hj
  have e : (fun s : ℂ ↦ Complex.GammaSeq s n) =
      (fun s : ℂ ↦ (n : ℂ) ^ s * (Nat.factorial n : ℂ)) / (∏ j ∈ Finset.range (n + 1), fun s : ℂ ↦ s + j) := by
    ext s
    simp [Complex.GammaSeq, Finset.prod_apply]
  rw [e, logDeriv_div]
  · rw [logDeriv_mul_const _ _ (by exact_mod_cast n.factorial_ne_zero), logDeriv_prod]
    · congr 1
      · rw [logDeriv_apply]
        have hd := ((hasDerivAt_id s).const_cpow (c := (n : ℂ)) (Or.inl hn')).deriv
        simp only [id, mul_one] at hd
        rw [show (HPow.hPow (n : ℂ) : ℂ → ℂ) = fun x ↦ (n : ℂ) ^ x from rfl, hd]
        field_simp [Complex.cpow_ne_zero_iff, hn']
      · refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [logDeriv_apply, deriv_add_const, deriv_id'']
    · exact fun j hj' ↦ hj j hj'
    · exact fun j _ ↦ differentiableAt_id.add_const _
  · simp [hn', Nat.factorial_ne_zero]
  · rw [Finset.prod_apply]; exact hP
  · exact (differentiableAt_id.const_cpow (Or.inl hn')).mul_const _
  · rw [show (∏ j ∈ Finset.range (n + 1), fun s : ℂ ↦ s + j) =
        fun s ↦ ∏ j ∈ Finset.range (n + 1), (s + (j : ℂ)) by ext; simp [Finset.prod_apply]]
    exact DifferentiableAt.fun_finsetProd fun j _ ↦ differentiableAt_id.add_const _

/-- **Gauss's limit** for the digamma function: `log n - ∑_{j ≤ n} 1/(s + j) → ψ(s)`. -/
theorem tendsto_digamma {s : ℂ} (hs : 0 < s.re) :
    Tendsto (fun n : ℕ ↦ Complex.log n - ∑ j ∈ Finset.range (n + 1), 1 / (s + j)) atTop
      (𝓝 (Complex.digamma s)) := by
  have hU : IsOpen {s : ℂ | 0 < s.re} := isOpen_lt continuous_const Complex.continuous_re
  have hD := (tendstoLocallyUniformlyOn_GammaSeq.deriv
    (eventually_ne_atTop 0 |>.mono fun n hn ↦ differentiableOn_GammaSeq hn) hU).tendsto_at hs
  have hG := Complex.GammaSeq_tendsto_Gamma s
  have hG0 : Complex.Gamma s ≠ 0 := Complex.Gamma_ne_zero_of_re_pos hs
  have := hD.div hG hG0
  rw [Complex.digamma_def, logDeriv_apply]
  refine this.congr' ?_
  filter_upwards [eventually_ne_atTop 0] with n hn
  rw [← logDeriv_GammaSeq hn hs, logDeriv_apply]
  rfl

end Young.Hybrid
