/-
A Perron-type formula with the kernel `1/(s(s+1))`.
-/
import Mathlib

/-!
# A Perron-type formula with the kernel `1/(s(s+1))`

For `c ≥ 1` and `w > 0`,

`∫ w^{c + 2πiξ} / ((c + 2πiξ)(c + 1 + 2πiξ)) dξ = (1 − 1/w)₊`  (`integral_cpow_mul_perronKernel`).

Hence, for a Dirichlet series `D(s) = ∑ bₙ n^{-s}` that converges absolutely at `c`,

`∑_{n ≤ y} bₙ (1 − n/y) = ∫ D(c + 2πiξ) y^{c + 2πiξ} / ((c + 2πiξ)(c + 1 + 2πiξ)) dξ`,

and so `|∑_{n ≤ y} bₙ (1 − n/y)| ≤ y^c ∫ G` whenever `|D(c + 2πiξ)| |kernel(ξ)| ≤ G(ξ)` with `G`
integrable (`norm_sum_smooth_le_of_LSeries_bound`).

The kernel formula is Fourier inversion for `v ↦ e^{-cv} (1 − e^{-v})` on `v ≥ 0`.
-/

open MeasureTheory Complex Real Set Filter FourierTransform

namespace ElliottHalberstam

/-- The kernel `1/((c + 2πiξ)(c + 1 + 2πiξ))`. -/
noncomputable def perronKernel (c ξ : ℝ) : ℂ :=
  1 / (((c : ℂ) + 2 * π * ξ * I) * ((c : ℂ) + 1 + 2 * π * ξ * I))

/-- The function `v ↦ e^{-cv} − e^{-(c+1)v}` on `v ≥ 0`, extended by zero. -/
noncomputable def perronFun (c v : ℝ) : ℂ :=
  if 0 ≤ v then cexp (-(c : ℂ) * v) - cexp (-((c : ℂ) + 1) * v) else 0

theorem perronFun_eq_indicator (c : ℝ) :
    perronFun c = Set.indicator (Ici (0 : ℝ))
      (fun v : ℝ ↦ cexp (-(c : ℂ) * v) - cexp (-((c : ℂ) + 1) * v)) := by
  funext v
  simp [perronFun, Set.indicator]

theorem continuous_perronFun (c : ℝ) : Continuous (perronFun c) := by
  unfold perronFun
  refine Continuous.if_le (by fun_prop) continuous_const continuous_const continuous_id ?_
  intro v hv
  simp [← hv]

theorem integrable_perronFun {c : ℝ} (hc : 0 < c) : Integrable (perronFun c) := by
  rw [perronFun_eq_indicator, integrable_indicator_iff measurableSet_Ici,
    integrableOn_Ici_iff_integrableOn_Ioi]
  exact (integrableOn_exp_mul_complex_Ioi (a := -(c : ℂ)) (by simpa using hc) 0).sub
    (integrableOn_exp_mul_complex_Ioi (a := -((c : ℂ) + 1)) (by simp; linarith) 0)

theorem add_mul_I_ne_zero {c : ℝ} (hc : 0 < c) (ξ : ℝ) : (c : ℂ) + 2 * π * ξ * I ≠ 0 := by
  intro h
  have := congrArg Complex.re h
  simp at this
  linarith

/-- The Fourier transform of `perronFun c` is `perronKernel c`. -/
theorem fourier_perronFun {c : ℝ} (hc : 0 < c) (ξ : ℝ) :
    𝓕 (perronFun c) ξ = perronKernel c ξ := by
  have h1 := add_mul_I_ne_zero hc ξ
  have h2 : (c : ℂ) + 1 + 2 * π * ξ * I ≠ 0 := by
    have := add_mul_I_ne_zero (show (0 : ℝ) < c + 1 by linarith) ξ
    push_cast at this; exact this
  set a₁ : ℂ := -((c : ℂ) + 2 * π * ξ * I) with ha₁
  set a₂ : ℂ := -((c : ℂ) + 1 + 2 * π * ξ * I) with ha₂
  have ha₁re : a₁.re < 0 := by simp [ha₁]; linarith
  have ha₂re : a₂.re < 0 := by simp [ha₂]; linarith
  rw [Real.fourier_real_eq_integral_exp_smul]
  have hint : ∀ v : ℝ, cexp (↑(-2 * π * v * ξ) * I) • perronFun c v
      = Set.indicator (Ici (0 : ℝ)) (fun v : ℝ ↦ cexp (a₁ * v) - cexp (a₂ * v)) v := by
    intro v
    rw [perronFun_eq_indicator]
    by_cases hv : v ∈ Ici (0 : ℝ)
    · rw [Set.indicator_of_mem hv, Set.indicator_of_mem hv, smul_eq_mul, mul_sub, ← Complex.exp_add,
        ← Complex.exp_add]
      congr 2 <;> · (first | rw [ha₁] | rw [ha₂]); push_cast; ring
    · rw [Set.indicator_of_notMem hv, Set.indicator_of_notMem hv, smul_zero]
  simp_rw [hint]
  rw [integral_indicator measurableSet_Ici, integral_Ici_eq_integral_Ioi,
    integral_sub (integrableOn_exp_mul_complex_Ioi ha₁re 0)
      (integrableOn_exp_mul_complex_Ioi ha₂re 0),
    integral_exp_mul_complex_Ioi ha₁re, integral_exp_mul_complex_Ioi ha₂re]
  simp only [ofReal_zero, mul_zero, Complex.exp_zero, perronKernel]
  rw [ha₁, ha₂]
  field_simp
  ring

/-- `|c + 2πiξ| ≥ (1 + |ξ|)/2` for `c ≥ 1`. -/
theorem half_le_norm_add_mul_I {c : ℝ} (hc : 1 ≤ c) (ξ : ℝ) :
    (1 + |ξ|) / 2 ≤ ‖(c : ℂ) + 2 * π * ξ * I‖ := by
  have hre : ((c : ℂ) + 2 * π * ξ * I).re = c := by simp
  have him : ((c : ℂ) + 2 * π * ξ * I).im = 2 * π * ξ := by simp
  have h1 := Complex.abs_re_le_norm ((c : ℂ) + 2 * π * ξ * I)
  have h2 := Complex.abs_im_le_norm ((c : ℂ) + 2 * π * ξ * I)
  rw [hre, abs_of_pos (by linarith)] at h1
  rw [him, abs_mul, abs_of_pos (by positivity)] at h2
  have hπ : 3 < π := Real.pi_gt_three
  have : |ξ| ≤ 2 * π * |ξ| := by nlinarith [abs_nonneg ξ]
  linarith

theorem norm_perronKernel_le {c : ℝ} (hc : 1 ≤ c) (ξ : ℝ) :
    ‖perronKernel c ξ‖ ≤ 4 * (1 + ‖ξ‖) ^ (-(2 : ℝ)) := by
  have h1 := half_le_norm_add_mul_I hc ξ
  have h2 := half_le_norm_add_mul_I (show (1 : ℝ) ≤ c + 1 by linarith) ξ
  push_cast at h2
  have hpos : 0 < (1 + |ξ|) / 2 := by positivity
  rw [perronKernel, norm_div, norm_one, norm_mul, Real.norm_eq_abs]
  calc 1 / (‖(c : ℂ) + 2 * π * ξ * I‖ * ‖(c : ℂ) + 1 + 2 * π * ξ * I‖)
      ≤ 1 / ((1 + |ξ|) / 2 * ((1 + |ξ|) / 2)) :=
        one_div_le_one_div_of_le (by positivity) (mul_le_mul h1 h2 hpos.le (norm_nonneg _))
    _ = 4 * (1 + |ξ|) ^ (-(2 : ℝ)) := by
        rw [Real.rpow_neg (by positivity), Real.rpow_two]; field_simp; ring

theorem measurable_perronKernel (c : ℝ) : Measurable (perronKernel c) := by
  unfold perronKernel
  fun_prop

theorem integrable_perronKernel {c : ℝ} (hc : 1 ≤ c) : Integrable (perronKernel c) :=
  Integrable.mono' ((integrable_one_add_norm (E := ℝ) (r := 2) (by simp)).const_mul 4)
    (measurable_perronKernel c).aestronglyMeasurable
    (Eventually.of_forall (norm_perronKernel_le hc))

/-- Fourier inversion for `perronFun`. -/
theorem integral_exp_mul_perronKernel {c : ℝ} (hc : 1 ≤ c) (u : ℝ) :
    ∫ ξ : ℝ, cexp (↑(2 * π * (ξ * u)) * I) * perronKernel c ξ = perronFun c u := by
  have hc0 : 0 < c := by linarith
  have hF : 𝓕 (perronFun c) = perronKernel c := funext (fourier_perronFun hc0)
  have h := (integrable_perronFun hc0).fourierInv_fourier_eq
    (by rw [hF]; exact integrable_perronKernel hc) (continuous_perronFun c).continuousAt (v := u)
  rw [hF, Real.fourierInv_eq'] at h
  simpa [mul_comm] using h

/-- **The kernel formula**: `∫ w^{c + 2πiξ} / ((c + 2πiξ)(c + 1 + 2πiξ)) dξ = (1 − 1/w)₊`. -/
theorem integral_cpow_mul_perronKernel {c : ℝ} (hc : 1 ≤ c) {w : ℝ} (hw : 0 < w) :
    ∫ ξ : ℝ, (w : ℂ) ^ ((c : ℂ) + 2 * π * ξ * I) * perronKernel c ξ
      = if 1 ≤ w then ((1 - 1 / w : ℝ) : ℂ) else 0 := by
  have h := integral_exp_mul_perronKernel hc (Real.log w)
  have hcpow : ∀ ξ : ℝ, (w : ℂ) ^ ((c : ℂ) + 2 * π * ξ * I)
      = ((w ^ c : ℝ) : ℂ) * cexp (↑(2 * π * (ξ * Real.log w)) * I) := by
    intro ξ
    rw [Complex.cpow_def_of_ne_zero (by exact_mod_cast hw.ne'), ← Complex.ofReal_log hw.le,
      Real.rpow_def_of_pos hw, Complex.ofReal_exp, ← Complex.exp_add]
    congr 1; push_cast; ring
  have hcpow' : ∀ ξ : ℝ, (w : ℂ) ^ ((c : ℂ) + 2 * π * ξ * I) * perronKernel c ξ
      = ((w ^ c : ℝ) : ℂ) * (cexp (↑(2 * π * (ξ * Real.log w)) * I) * perronKernel c ξ) :=
    fun ξ ↦ by rw [hcpow, mul_assoc]
  simp_rw [hcpow']
  rw [integral_const_mul, h, perronFun]
  have hiff : 0 ≤ Real.log w ↔ 1 ≤ w := Real.log_nonneg_iff hw
  by_cases h1 : 1 ≤ w
  · rw [if_pos (hiff.2 h1), if_pos h1]
    have e1 : cexp (-(c : ℂ) * (Real.log w : ℝ)) = ((w ^ (-c) : ℝ) : ℂ) := by
      rw [Real.rpow_def_of_pos hw, Complex.ofReal_exp]; congr 1; push_cast; ring
    have e2 : cexp (-((c : ℂ) + 1) * (Real.log w : ℝ)) = ((w ^ (-(c + 1)) : ℝ) : ℂ) := by
      rw [Real.rpow_def_of_pos hw, Complex.ofReal_exp]; congr 1; push_cast; ring
    rw [e1, e2, ← Complex.ofReal_sub, ← Complex.ofReal_mul]
    congr 1
    rw [Real.rpow_neg hw.le, Real.rpow_neg hw.le, Real.rpow_add hw, Real.rpow_one]
    have : w ^ c ≠ 0 := (Real.rpow_pos_of_pos hw c).ne'
    field_simp
  · rw [if_neg (fun h' ↦ h1 (hiff.1 h')), if_neg h1, mul_zero]

/-- **A Perron-type bound.**  If `∑ |bₙ| n^{-c} < ∞` and
`|D(c + 2πiξ)| |kernel(ξ)| ≤ G(ξ)` with `G` integrable, where `D` is the Dirichlet series of `b`,
then `|∑_{n ≤ y} bₙ (1 − n/y)| ≤ y^c ∫ G`. -/
theorem norm_sum_smooth_le_of_LSeries_bound {b : ℕ → ℂ} {c y : ℝ} (hc : 1 ≤ c) (hy : 0 < y)
    (hb : LSeriesSummable b c) {G : ℝ → ℝ} (hG : Integrable G)
    (hbound : ∀ ξ : ℝ, ‖LSeries b ((c : ℂ) + 2 * π * ξ * I)‖ * ‖perronKernel c ξ‖ ≤ G ξ) :
    ‖∑ n ∈ Finset.Ioc 0 ⌊y⌋₊, b n * ((1 - n / y : ℝ) : ℂ)‖ ≤ y ^ c * ∫ ξ, G ξ := by
  set s : ℝ → ℂ := fun ξ ↦ (c : ℂ) + 2 * π * ξ * I with hs
  have hsre : ∀ ξ, (s ξ).re = c := fun ξ ↦ by simp [hs]
  set F : ℕ → ℝ → ℂ := fun n ξ ↦ LSeries.term b (s ξ) n * ((y : ℂ) ^ (s ξ) * perronKernel c ξ)
    with hF
  have hK := integrable_perronKernel hc
  have hynorm : ∀ ξ, ‖(y : ℂ) ^ (s ξ)‖ = y ^ c := fun ξ ↦ by
    rw [Complex.norm_cpow_eq_rpow_re_of_pos hy, hsre]
  have htermnorm : ∀ n ξ, ‖LSeries.term b (s ξ) n‖ = ‖LSeries.term b c n‖ := fun n ξ ↦ by
    rw [LSeries.norm_term_eq, LSeries.norm_term_eq, hsre, Complex.ofReal_re]
  have hFnorm : ∀ n ξ, ‖F n ξ‖ = ‖LSeries.term b c n‖ * (y ^ c * ‖perronKernel c ξ‖) := fun n ξ ↦ by
    rw [hF]; simp only; rw [norm_mul, norm_mul, htermnorm, hynorm]
  -- the formula for each `n`
  have hFeq : ∀ n : ℕ, n ≠ 0 → ∀ ξ, F n ξ
      = b n * (((y / n : ℝ) : ℂ) ^ (s ξ) * perronKernel c ξ) := by
    intro n hn ξ
    have hn0 : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero hn
    have hsplit : (y : ℂ) ^ (s ξ) = ((y / n : ℝ) : ℂ) ^ (s ξ) * ((n : ℝ) : ℂ) ^ (s ξ) := by
      rw [← Complex.mul_cpow_ofReal_nonneg (by positivity) hn0.le, ← Complex.ofReal_mul,
        div_mul_cancel₀ _ hn0.ne']
    have hnne : ((n : ℝ) : ℂ) ^ (s ξ) ≠ 0 := by
      rw [Ne, Complex.cpow_eq_zero_iff]; push_cast
      exact fun h ↦ hn (by exact_mod_cast h.1)
    rw [hF]; simp only
    rw [LSeries.term_def, if_neg hn, hsplit]
    rw [Complex.ofReal_natCast] at hnne ⊢
    field_simp
  have hmeas : ∀ n, AEStronglyMeasurable (F n) := by
    intro n
    refine Measurable.aestronglyMeasurable ?_
    rcases eq_or_ne n 0 with rfl | hn
    · simp [hF]
    · have : F n = fun ξ ↦ b n * (((y / n : ℝ) : ℂ) ^ (s ξ) * perronKernel c ξ) :=
        funext (hFeq n hn)
      rw [this]
      have hn0 : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero hn
      have hw : ((y / n : ℝ) : ℂ) ≠ 0 := by
        exact_mod_cast (div_pos hy hn0).ne'
      have hcont : Continuous fun ξ : ℝ ↦ ((y / n : ℝ) : ℂ) ^ (s ξ) :=
        Continuous.const_cpow (by rw [hs]; fun_prop) (Or.inl hw)
      exact measurable_const.mul (hcont.measurable.mul (measurable_perronKernel c))
  have hFint : ∀ n, Integrable (F n) := fun n ↦
    Integrable.mono' ((hK.norm.const_mul (y ^ c)).const_mul ‖LSeries.term b c n‖) (hmeas n)
      (Eventually.of_forall fun ξ ↦ (hFnorm n ξ).le)
  have hFsum : Summable fun n ↦ ∫ ξ, ‖F n ξ‖ := by
    have : (fun n ↦ ∫ ξ, ‖F n ξ‖)
        = fun n ↦ ‖LSeries.term b c n‖ * (y ^ c * ∫ ξ, ‖perronKernel c ξ‖) := by
      funext n
      simp_rw [hFnorm]
      rw [integral_const_mul, integral_const_mul]
    rw [this]
    exact hb.norm.mul_right _
  have hswap := integral_tsum_of_summable_integral_norm hFint hFsum
  have htsum : ∀ ξ, ∑' n, F n ξ = LSeries b (s ξ) * ((y : ℂ) ^ (s ξ) * perronKernel c ξ) :=
    fun ξ ↦ by rw [hF]; simp only; rw [tsum_mul_right, LSeries]
  simp_rw [htsum] at hswap
  have hint : ∀ n, ∫ ξ, F n ξ
      = if n ∈ Finset.Ioc 0 ⌊y⌋₊ then b n * ((1 - n / y : ℝ) : ℂ) else 0 := by
    intro n
    rcases eq_or_ne n 0 with rfl | hn
    · simp [hF]
    · have hn0 : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero hn
      simp_rw [hFeq n hn]
      rw [integral_const_mul]
      have := integral_cpow_mul_perronKernel hc (div_pos hy hn0)
      simp only [hs] at this ⊢
      rw [this]
      have hiff : 1 ≤ y / n ↔ n ∈ Finset.Ioc 0 ⌊y⌋₊ := by
        rw [le_div_iff₀ hn0, one_mul, Finset.mem_Ioc, Nat.le_floor_iff hy.le]
        exact ⟨fun h ↦ ⟨Nat.pos_of_ne_zero hn, h⟩, fun h ↦ h.2⟩
      by_cases h1 : 1 ≤ y / n
      · rw [if_pos h1, if_pos (hiff.1 h1)]
        congr 2
        field_simp
      · rw [if_neg h1, if_neg (fun h ↦ h1 (hiff.2 h)), mul_zero]
  have hfin : ∑' n, ∫ ξ, F n ξ = ∑ n ∈ Finset.Ioc 0 ⌊y⌋₊, b n * ((1 - n / y : ℝ) : ℂ) := by
    rw [tsum_eq_sum (s := Finset.Ioc 0 ⌊y⌋₊) (fun n hn ↦ by rw [hint, if_neg hn])]
    exact Finset.sum_congr rfl fun n hn ↦ by rw [hint, if_pos hn]
  rw [← hfin, hswap, ← integral_const_mul]
  refine norm_integral_le_of_norm_le (hG.const_mul _) (Eventually.of_forall fun ξ ↦ ?_)
  rw [norm_mul, norm_mul, hynorm]
  have := hbound ξ
  have hyc : 0 ≤ y ^ c := (Real.rpow_pos_of_pos hy c).le
  calc ‖LSeries b (s ξ)‖ * (y ^ c * ‖perronKernel c ξ‖)
      = y ^ c * (‖LSeries b (s ξ)‖ * ‖perronKernel c ξ‖) := by ring
    _ ≤ y ^ c * G ξ := mul_le_mul_of_nonneg_left this hyc

end ElliottHalberstam
