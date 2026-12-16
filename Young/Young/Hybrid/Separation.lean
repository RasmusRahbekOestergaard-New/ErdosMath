/-
Copyright 2026 Rasmus Rahbek Østergaard and contributors. Licensed under the Apache License 2.0.
-/
import Mathlib

/-!
# Separation of variables (blueprint, Lemma 5.2′, stage 5): the Fourier tools

A weight `F(m₁, m₂)` that couples `m₁` and `m₂` is separated by Fourier inversion in the log
variables. We work on `ℂ ≅ ℝ²` as a real inner product space, with `⟪w, z⟫ = w.re z.re + w.im z.im`.

* `fourier_inversion_of_compact`: a smooth compactly supported `f : ℂ → ℂ` satisfies
  `f z = ∫ e(⟪w, z⟫) 𝓕f(w) dw`, with `𝓕f` integrable.
* `one_add_norm_pow_mul_norm_fourier_le`: `(1 + ‖w‖)^4 ‖𝓕f(w)‖ ≤ 136 ∑_{j ≤ 4} ∫ ‖D^j f‖`.
* `integral_norm_le_of_support`: if `‖g‖ ≤ B` and `g` vanishes off a set `S` of finite measure,
  then `∫ ‖g‖ ≤ vol(S) B`.

The weight of the blueprint, `v(m₂/M) ω₀((m₁-m₂)/V) ((m₁-m₂)/V)^{s-1}`, is `fSep` at the point
`ptSep M V m₁ m₂ = log(m₂/M) + iζ`, `ζ = (log(m₁/m₂) - log(1 + R/16))/min(R, 1)`, `R = V/M`
(`fSep_ptSep`). In these coordinates the weight is supported in a fixed box and all its
derivatives up to order 4 are `≪ (1 + |s|)^4`, uniformly in `M`, `V` (`exists_bound_fSep`). So:

* `separation`: `fSep = 𝓕⁻(𝓕 fSep)`, `𝓕 fSep` is integrable, and
  `(1 + ‖w‖)^4 |𝓕 fSep(w)| ≤ C (1 + |s|)^4` for `0 ≤ Re s ≤ 2`.

Since `e(⟪w, ptSep⟫) = (m₂/M)^{2πi w.re} ((m₁/m₂)/(1 + R/16))^{2πi w.im / L}`, this writes the
weight as `∫ H(w) m₂^{iu} (m₁/m₂)^{iτ} dw` with `u = 2π w.re`, `τ = 2π w.im/L` and
`|H| = |𝓕 fSep|`. This is the blueprint's Lemma 5.2′, with `U = 1/L` for the τ-scale; the
`ŵ(T log(m₁/m₂))` factor is kept as the original `t`-integral instead of being folded into the
weight.
-/

open MeasureTheory Set Complex FourierTransform Filter Topology
open scoped ContDiff

namespace Young.Hybrid

theorem inner_complex_real (w z : ℂ) : inner ℝ w z = w.re * z.re + w.im * z.im := by
  rw [Complex.inner, mul_comm]
  simp [Complex.mul_re]

/-- **Fourier inversion** for smooth compactly supported `f : ℂ → ℂ`. -/
theorem fourier_inversion_of_compact {f : ℂ → ℂ} (h₁ : HasCompactSupport f)
    (h₂ : ContDiff ℝ ∞ f) :
    Integrable (𝓕 f) ∧ ∀ z, f z = ∫ w, 𝐞 (inner ℝ w z) • 𝓕 f w := by
  set S : SchwartzMap ℂ ℂ := h₁.toSchwartzMap h₂
  have hS : (S : ℂ → ℂ) = f := rfl
  have hint : Integrable (𝓕 f) := by
    have := (𝓕 S).integrable (μ := volume)
    rwa [SchwartzMap.fourier_coe, hS] at this
  refine ⟨hint, fun z ↦ ?_⟩
  have hinv := (h₂.continuous).fourierInv_fourier_eq (h₁.toSchwartzMap h₂).integrable hint
  rw [← Real.fourierInv_eq, hinv]

theorem integrable_norm_iteratedFDeriv {f : ℂ → ℂ} (h₁ : HasCompactSupport f)
    (h₂ : ContDiff ℝ ∞ f) (n : ℕ) : Integrable fun v ↦ ‖iteratedFDeriv ℝ n f v‖ :=
  ((h₂.continuous_iteratedFDeriv (by exact_mod_cast le_top)).norm).integrable_of_hasCompactSupport
    (h₁.iteratedFDeriv n).norm

/-- **Decay of the Fourier transform**:
`(1 + ‖w‖)^4 ‖𝓕f(w)‖ ≤ 136 ∑_{j ≤ 4} ∫ ‖D^j f‖`. -/
theorem one_add_norm_pow_mul_norm_fourier_le {f : ℂ → ℂ} (h₁ : HasCompactSupport f)
    (h₂ : ContDiff ℝ ∞ f) (w : ℂ) :
    (1 + ‖w‖) ^ 4 * ‖𝓕 f w‖ ≤
      136 * ∑ j ∈ Finset.range 5, ∫ v, ‖iteratedFDeriv ℝ j f v‖ := by
  have hint : ∀ k n : ℕ, k ≤ (0 : ℕ∞) → n ≤ ((4 : ℕ) : ℕ∞) →
      Integrable (fun v ↦ ‖v‖ ^ k * ‖iteratedFDeriv ℝ n f v‖) := by
    intro k n hk _
    have hk0 : k = 0 := by exact_mod_cast nonpos_iff_eq_zero.1 hk
    subst hk0
    simpa using integrable_norm_iteratedFDeriv h₁ h₂ n
  have h4 := Real.pow_mul_norm_iteratedFDeriv_fourier_le (h₂.of_le (by exact_mod_cast le_top))
    hint (k := 0) (n := 4) le_rfl le_rfl w
  have h0 : ‖𝓕 f w‖ ≤ ∫ v, ‖f v‖ := Real.norm_fourier_le_integral_norm f w
  simp only [pow_zero, one_mul, zero_add, Finset.range_one, Finset.singleton_product,
    Finset.sum_map, Function.Embedding.sectR_apply, mul_zero, iteratedFDeriv_zero_eq_comp,
    Function.comp_apply, norm_iteratedFDeriv_zero, LinearIsometryEquiv.norm_map,
    Function.Embedding.sectR_apply] at h4
  norm_num at h4
  have hI : ∀ j, 0 ≤ ∫ v, ‖iteratedFDeriv ℝ j f v‖ := fun j ↦
    integral_nonneg fun _ ↦ norm_nonneg _
  have hf0 : ∫ v, ‖f v‖ = ∫ v, ‖iteratedFDeriv ℝ 0 f v‖ := by
    simp [norm_iteratedFDeriv_zero]
  set SS := ∑ j ∈ Finset.range 5, ∫ v, ‖iteratedFDeriv ℝ j f v‖
  have hle0 : ∫ v, ‖f v‖ ≤ SS := by
    rw [hf0]
    exact Finset.single_le_sum (fun j _ ↦ hI j) (by simp)
  have hpow : (1 + ‖w‖) ^ 4 ≤ 8 * (1 + ‖w‖ ^ 4) := by
    have hw := norm_nonneg w
    nlinarith [sq_nonneg (‖w‖ - 1), sq_nonneg (‖w‖ ^ 2 - 1), sq_nonneg (‖w‖ + 1),
      mul_nonneg hw (sq_nonneg (‖w‖ - 1)), mul_nonneg (mul_nonneg hw hw) (sq_nonneg (‖w‖ - 1))]
  have hF := norm_nonneg (𝓕 f w)
  calc (1 + ‖w‖) ^ 4 * ‖𝓕 f w‖ ≤ 8 * (1 + ‖w‖ ^ 4) * ‖𝓕 f w‖ :=
        mul_le_mul_of_nonneg_right hpow hF
    _ = 8 * ‖𝓕 f w‖ + 8 * (‖w‖ ^ 4 * ‖𝓕 f w‖) := by ring
    _ ≤ 8 * SS + 8 * (16 * SS) := by
        have h4' : ‖w‖ ^ 4 * ‖𝓕 f w‖ ≤ 16 * SS := h4.trans (le_of_eq (by rfl))
        linarith [h0.trans hle0]
    _ = 136 * SS := by ring

/-- If `‖g‖ ≤ B` on a set `S` of finite measure and `g = 0` off `S`, then `∫ ‖g‖ ≤ vol(S) B`. -/
theorem integral_norm_le_of_support {E : Type*} [NormedAddCommGroup E] {g : ℂ → E} {S : Set ℂ}
    (hS : MeasurableSet S) (hSf : volume S < ⊤) {B : ℝ}
    (hgB : ∀ v, ‖g v‖ ≤ B) (hg0 : ∀ v, v ∉ S → g v = 0) :
    ∫ v, ‖g v‖ ≤ volume.real S * B := by
  have : (fun v ↦ ‖g v‖) = S.indicator (fun v ↦ ‖g v‖) := by
    ext v
    by_cases hv : v ∈ S
    · rw [indicator_of_mem hv]
    · rw [indicator_of_notMem hv, hg0 v hv, norm_zero]
  rw [this, integral_indicator hS]
  have : IsFiniteMeasure (volume.restrict S) := isFiniteMeasure_restrict.2 hSf.ne
  calc ∫ v in S, ‖g v‖ ≤ ∫ _v in S, B :=
        integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _)
          (integrable_const B) (Filter.Eventually.of_forall hgB)
    _ = volume.real S * B := by rw [setIntegral_const, smul_eq_mul]

/-! ### The separated weight

With `R = V/M` and `L = min(R, 1)`, put `x = log(m₂/M)` and `ζ = (log(m₁/m₂) - log(1 + R/16))/L`.
Then `(m₁ - m₂)/V = e^x h(ζ)` with `h(ζ) = ((1 + R/16) e^{Lζ} - 1)/R`, and the weight
`v(m₂/M) ω₀((m₁-m₂)/V) ((m₁-m₂)/V)^{s-1}` becomes `fSep(x + iζ)`, a smooth function supported in a
fixed box whose derivatives are `≪ (1 + |s|)^4`, uniformly in `M`, `V` and `T`. -/

/-- `h(ζ) = ((1 + R/16) e^{Lζ} - 1)/R`, `L = min(R, 1)`. -/
noncomputable def hSep (R ζ : ℝ) : ℝ := ((1 + R / 16) * Real.exp (min R 1 * ζ) - 1) / R

/-- `g(z) = e^{Re z} h(Im z)`; on the sums this is `(m₁ - m₂)/V`. -/
noncomputable def gSep (R : ℝ) (z : ℂ) : ℝ := Real.exp z.re * hSep R z.im

theorem contDiff_hSep (R : ℝ) : ContDiff ℝ ∞ (hSep R) := by
  unfold hSep
  fun_prop

theorem contDiff_gSep (R : ℝ) : ContDiff ℝ ∞ (gSep R) := by
  unfold gSep
  exact (Real.contDiff_exp.comp reCLM.contDiff).mul ((contDiff_hSep R).comp imCLM.contDiff)

theorem iteratedDeriv_hSep (R : ℝ) {b : ℕ} (hb : 0 < b) (ζ : ℝ) :
    iteratedDeriv b (hSep R) ζ =
      (min R 1) ^ b * ((1 + R / 16) * Real.exp (min R 1 * ζ)) / R := by
  have : hSep R = fun ζ ↦ (-1 / R) + ((1 + R / 16) / R) * Real.exp (min R 1 * ζ) := by
    ext ζ; unfold hSep; ring
  rw [this, iteratedDeriv_const_add hb, iteratedDeriv_const_mul_field,
    _root_.iteratedDeriv_exp_const_mul]
  ring

/-- On the relevant set, `|h^{(b)}(ζ)| ≤ 5`. -/
theorem abs_iteratedDeriv_hSep_le {R : ℝ} (hR : 0 < R) {ζ : ℝ} (hh : hSep R ζ ≤ 4)
    (hh0 : 0 ≤ hSep R ζ) (b : ℕ) : |iteratedDeriv b (hSep R) ζ| ≤ 5 := by
  rcases Nat.eq_zero_or_pos b with rfl | hb
  · rw [iteratedDeriv_zero, abs_of_nonneg hh0]; linarith
  rw [iteratedDeriv_hSep R hb]
  have hL0 : 0 < min R 1 := lt_min hR one_pos
  have hL1 : min R 1 ≤ 1 := min_le_right _ _
  have hLR : min R 1 ≤ R := min_le_left _ _
  have hE : (1 + R / 16) * Real.exp (min R 1 * ζ) / R = hSep R ζ + 1 / R := by
    unfold hSep; field_simp; ring
  have hpow : (min R 1) ^ b ≤ min R 1 := by
    calc (min R 1) ^ b ≤ (min R 1) ^ 1 := pow_le_pow_of_le_one hL0.le hL1 hb
      _ = min R 1 := pow_one _
  have hpos : 0 ≤ (min R 1) ^ b * ((1 + R / 16) * Real.exp (min R 1 * ζ)) / R := by positivity
  rw [abs_of_nonneg hpos, mul_div_assoc, hE, mul_add]
  have h1 : (min R 1) ^ b * hSep R ζ ≤ 4 := by
    calc (min R 1) ^ b * hSep R ζ ≤ 1 * 4 :=
          mul_le_mul (pow_le_one₀ hL0.le hL1) hh hh0 (by norm_num)
      _ = 4 := by norm_num
  have h2 : (min R 1) ^ b * (1 / R) ≤ 1 := by
    rw [mul_one_div, div_le_one hR]; linarith
  linarith

theorem norm_iteratedFDeriv_comp_reCLM_le {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {φ : ℝ → F} (hφ : ContDiff ℝ ∞ φ) (i : ℕ) (z : ℂ) :
    ‖iteratedFDeriv ℝ i (φ ∘ reCLM) z‖ ≤ ‖iteratedFDeriv ℝ i φ z.re‖ := by
  rw [reCLM.iteratedFDeriv_comp_right hφ z (by exact_mod_cast le_top)]
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans (le_of_eq ?_)
  simp [reCLM_norm]

theorem norm_iteratedFDeriv_comp_imCLM_le {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {φ : ℝ → F} (hφ : ContDiff ℝ ∞ φ) (i : ℕ) (z : ℂ) :
    ‖iteratedFDeriv ℝ i (φ ∘ imCLM) z‖ ≤ ‖iteratedFDeriv ℝ i φ z.im‖ := by
  rw [imCLM.iteratedFDeriv_comp_right hφ z (by exact_mod_cast le_top)]
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans (le_of_eq ?_)
  simp [imCLM_norm]

/-- **`‖D^i g(z)‖ ≤ 80^i`** at the points with `e^{Re z} ≤ 8` and `0 ≤ h(Im z) ≤ 4`. -/
theorem norm_iteratedFDeriv_gSep_le {R : ℝ} (hR : 0 < R) {z : ℂ} (hx : Real.exp z.re ≤ 8)
    (hh0 : 0 ≤ hSep R z.im) (hh : hSep R z.im ≤ 4) {i : ℕ} (hi : 1 ≤ i) :
    ‖iteratedFDeriv ℝ i (gSep R) z‖ ≤ 80 ^ i := by
  have hg : gSep R = fun z ↦ (Real.exp ∘ reCLM) z * (hSep R ∘ imCLM) z := rfl
  rw [hg]
  refine (norm_iteratedFDeriv_mul_le (Real.contDiff_exp.comp reCLM.contDiff)
    ((contDiff_hSep R).comp imCLM.contDiff) z (by exact_mod_cast le_top)).trans ?_
  have hA : ∀ a, ‖iteratedFDeriv ℝ a (Real.exp ∘ reCLM) z‖ ≤ 8 := fun a ↦ by
    refine (norm_iteratedFDeriv_comp_reCLM_le Real.contDiff_exp a z).trans ?_
    rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv, iteratedDeriv_eq_iterate, Real.iter_deriv_exp,
      Real.norm_eq_abs,
      abs_of_pos (Real.exp_pos _)]
    exact hx
  have hB : ∀ b, ‖iteratedFDeriv ℝ b (hSep R ∘ imCLM) z‖ ≤ 5 := fun b ↦ by
    refine (norm_iteratedFDeriv_comp_imCLM_le (contDiff_hSep R) b z).trans ?_
    rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv, Real.norm_eq_abs]
    exact abs_iteratedDeriv_hSep_le hR hh hh0 b
  calc ∑ a ∈ Finset.range (i + 1), (i.choose a : ℝ) * ‖iteratedFDeriv ℝ a (Real.exp ∘ reCLM) z‖ *
        ‖iteratedFDeriv ℝ (i - a) (hSep R ∘ imCLM) z‖
      ≤ ∑ a ∈ Finset.range (i + 1), (i.choose a : ℝ) * 8 * 5 := by
        refine Finset.sum_le_sum fun a _ ↦ ?_
        gcongr
        · exact hA a
        · exact hB _
    _ = 40 * 2 ^ i := by
        rw [← Finset.sum_mul, ← Finset.sum_mul]
        have := Nat.sum_range_choose i
        rw [show ∑ a ∈ Finset.range (i + 1), (i.choose a : ℝ) = 2 ^ i by exact_mod_cast this]
        ring
    _ ≤ 80 ^ i := by
        obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hi
        rw [pow_add, pow_add, pow_one, pow_one]
        have : (2 : ℝ) ^ j ≤ 80 ^ j := pow_le_pow_left₀ (by norm_num) (by norm_num) j
        nlinarith [pow_pos (show (0 : ℝ) < 2 by norm_num) j]

/-- `E_s(t) = e^{(s-1)t}` for real `t`. -/
noncomputable def expSep (s : ℂ) (t : ℝ) : ℂ := cexp ((s - 1) * t)

theorem contDiff_expSep (s : ℂ) : ContDiff ℝ ∞ (expSep s) := by
  unfold expSep
  exact Complex.contDiff_exp.comp ((contDiff_const.mul ofRealCLM.contDiff))

theorem iteratedDeriv_expSep (s : ℂ) (n : ℕ) :
    iteratedDeriv n (expSep s) = fun t ↦ (s - 1) ^ n * expSep s t := by
  induction n with
  | zero => ext t; simp
  | succ n ih =>
    rw [iteratedDeriv_succ, ih]
    ext t
    have h : HasDerivAt (fun t : ℝ ↦ (s - 1) ^ n * expSep s t) ((s - 1) ^ n * ((s - 1) * expSep s t)) t := by
      unfold expSep
      have h1 : HasDerivAt (fun t : ℝ ↦ (s - 1) * (t : ℂ)) ((s - 1) * 1) t :=
        ((hasDerivAt_id t).ofReal_comp).const_mul (s - 1)
      have h2 := h1.cexp
      simpa [mul_comm, mul_assoc, mul_left_comm] using h2.const_mul ((s - 1) ^ n)
    rw [h.deriv]
    ring

theorem norm_expSep (s : ℂ) (t : ℝ) : ‖expSep s t‖ = Real.exp ((s.re - 1) * t) := by
  unfold expSep
  rw [Complex.norm_exp]
  simp

/-- `‖D^i E_s(t)‖ = |s - 1|^i e^{(Re s - 1)t}`. -/
theorem norm_iteratedFDeriv_expSep (s : ℂ) (i : ℕ) (t : ℝ) :
    ‖iteratedFDeriv ℝ i (expSep s) t‖ = ‖s - 1‖ ^ i * Real.exp ((s.re - 1) * t) := by
  rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv, iteratedDeriv_expSep, norm_mul, norm_pow,
    norm_expSep]

/-- `ψ_s(y) = ω₀(y) e^{(s-1) log y}`, which is `ω₀(y) y^{s-1}` for `y > 0`. -/
noncomputable def psiSep (ω₀ : ℝ → ℝ) (s : ℂ) (y : ℝ) : ℂ := (ω₀ y : ℂ) * expSep s (Real.log y)

theorem psiSep_eq_zero_of_lt {ω₀ : ℝ → ℝ} (hω : tsupport ω₀ ⊆ Icc (1 / 2) 2) (s : ℂ) {y : ℝ}
    (hy : y ∉ Icc (1 / 2 : ℝ) 2) : psiSep ω₀ s y = 0 := by
  unfold psiSep
  rw [image_eq_zero_of_notMem_tsupport (fun h ↦ hy (hω h)), Complex.ofReal_zero, zero_mul]

theorem contDiff_psiSep {ω₀ : ℝ → ℝ} (hω₀ : ContDiff ℝ ∞ ω₀) (hω : tsupport ω₀ ⊆ Icc (1 / 2) 2)
    (s : ℂ) : ContDiff ℝ ∞ (psiSep ω₀ s) := by
  rw [contDiff_iff_contDiffAt]
  intro y
  rcases lt_or_ge 0 y with hy | hy
  · unfold psiSep
    refine (ofRealCLM.contDiff.comp hω₀).contDiffAt.mul ?_
    exact (contDiff_expSep s).contDiffAt.comp y (Real.contDiffAt_log.2 hy.ne')
  · have hev : psiSep ω₀ s =ᶠ[𝓝 y] fun _ ↦ 0 := by
      filter_upwards [Iio_mem_nhds (show y < 1 / 2 by linarith)] with x hx
      exact psiSep_eq_zero_of_lt hω s fun h ↦ absurd h.1 (not_le.2 hx)
    exact contDiffAt_const.congr_of_eventuallyEq hev

theorem tsupport_psiSep_subset {ω₀ : ℝ → ℝ} (hω : tsupport ω₀ ⊆ Icc (1 / 2) 2) (s : ℂ) :
    tsupport (psiSep ω₀ s) ⊆ Icc (1 / 2) 2 := by
  refine closure_minimal (fun y hy ↦ ?_) isClosed_Icc
  by_contra h
  exact hy (psiSep_eq_zero_of_lt hω s h)

/-- **`‖D^i ψ_s(y)‖ ≤ C (1 + |s|)^4`** for `i ≤ 4` and `0 ≤ Re s ≤ 2`. -/
theorem exists_bound_psiSep {ω₀ : ℝ → ℝ} (hω₀ : ContDiff ℝ ∞ ω₀)
    (hω : tsupport ω₀ ⊆ Icc (1 / 2) 2) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ s : ℂ, 0 ≤ s.re → s.re ≤ 2 → ∀ i ≤ 4, ∀ y,
      ‖iteratedFDeriv ℝ i (psiSep ω₀ s) y‖ ≤ C * (1 + ‖s‖) ^ 4 := by
  -- bounds for `ω₀` (by compact support) and for `log` on `[1/2, 2]` (by compactness)
  have hωc : HasCompactSupport (fun y ↦ (ω₀ y : ℂ)) :=
    HasCompactSupport.intro isCompact_Icc fun y hy ↦ by
      rw [image_eq_zero_of_notMem_tsupport (fun h ↦ hy (hω h)), Complex.ofReal_zero]
  obtain ⟨Cω, hCω0, hCω⟩ := hωc.exists_bound_iteratedFDeriv (ofRealCLM.contDiff.comp hω₀) 4
  have hU : IsOpen (Ioi (0 : ℝ)) := isOpen_Ioi
  have hUd : UniqueDiffOn ℝ (Ioi (0 : ℝ)) := hU.uniqueDiffOn
  have hlog : ContDiffOn ℝ ∞ Real.log (Ioi 0) :=
    Real.contDiffOn_log.mono fun y hy ↦ ne_of_gt hy
  have hK : ∀ i : ℕ, ∃ K, ∀ y ∈ Icc (1 / 2 : ℝ) 2, ‖iteratedFDerivWithin ℝ i Real.log (Ioi 0) y‖ ≤ K :=
    fun i ↦ isCompact_Icc.exists_bound_of_continuousOn
      ((hlog.continuousOn_iteratedFDerivWithin (by exact_mod_cast le_top) hUd).mono
        fun y hy ↦ lt_of_lt_of_le (by norm_num) hy.1)
  choose K hKb using hK
  set D : ℝ := 1 + ∑ i ∈ Finset.range 5, |K i|
  have hD1 : 1 ≤ D := by have := Finset.sum_nonneg fun i (_ : i ∈ Finset.range 5) ↦ abs_nonneg (K i); linarith
  have hKD : ∀ i, 1 ≤ i → i ≤ 4 → ∀ y ∈ Icc (1 / 2 : ℝ) 2,
      ‖iteratedFDerivWithin ℝ i Real.log (Ioi 0) y‖ ≤ D ^ i := by
    intro i hi1 hi4 y hy
    refine (hKb i y hy).trans ((le_abs_self _).trans ?_)
    have : |K i| ≤ D := by
      have := Finset.single_le_sum (fun j (_ : j ∈ Finset.range 5) ↦ abs_nonneg (K j))
        (Finset.mem_range.2 (show i < 5 by omega))
      linarith
    exact this.trans (le_self_pow₀ hD1 (by omega))
  refine ⟨16 * Cω * (24 * 3 * D ^ 4), by positivity, ?_⟩
  intro s hs0 hs2 i hi y
  by_cases hy : y ∈ tsupport (psiSep ω₀ s)
  swap
  · have hsub := support_iteratedFDeriv_subset (𝕜 := ℝ) (f := psiSep ω₀ s) i
    rw [Function.notMem_support.1 (fun h ↦ hy (hsub h)), norm_zero]
    positivity
  have hyI := tsupport_psiSep_subset hω s hy
  have hy0 : y ∈ Ioi (0 : ℝ) := lt_of_lt_of_le (by norm_num) hyI.1
  have hlogy : |Real.log y| ≤ 1 := by
    rw [abs_le]
    constructor
    · have := Real.log_le_log (by norm_num) hyI.1
      have h2 : Real.log (1 / 2) ≥ -1 := by
        rw [one_div, Real.log_inv]
        linarith [Real.log_two_lt_d9]
      linarith
    · have := Real.log_le_log (lt_of_lt_of_le (by norm_num) hyI.1) hyI.2
      linarith [Real.log_two_lt_d9]
  -- the exponential factor
  have hE : ∀ j ≤ i, ‖iteratedFDerivWithin ℝ j (expSep s) univ (Real.log y)‖ ≤ 3 * (1 + ‖s‖) ^ i := by
    intro j hj
    rw [iteratedFDerivWithin_univ, norm_iteratedFDeriv_expSep]
    have h1 : ‖s - 1‖ ^ j ≤ (1 + ‖s‖) ^ i := by
      calc ‖s - 1‖ ^ j ≤ (1 + ‖s‖) ^ j := by
            gcongr
            calc ‖s - 1‖ ≤ ‖s‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
              _ = 1 + ‖s‖ := by rw [norm_one, add_comm]
        _ ≤ (1 + ‖s‖) ^ i := pow_le_pow_right₀ (by linarith [norm_nonneg s]) hj
    have h2 : Real.exp ((s.re - 1) * Real.log y) ≤ 3 := by
      have : (s.re - 1) * Real.log y ≤ 1 := by
        have ha : |s.re - 1| ≤ 1 := by rw [abs_le]; constructor <;> linarith
        calc (s.re - 1) * Real.log y ≤ |(s.re - 1) * Real.log y| := le_abs_self _
          _ = |s.re - 1| * |Real.log y| := abs_mul _ _
          _ ≤ 1 * 1 := mul_le_mul ha hlogy (abs_nonneg _) (by norm_num)
          _ = 1 := by norm_num
      calc Real.exp ((s.re - 1) * Real.log y) ≤ Real.exp 1 := Real.exp_le_exp.2 this
        _ ≤ 3 := by linarith [Real.exp_one_lt_d9]
    calc ‖s - 1‖ ^ j * Real.exp ((s.re - 1) * Real.log y) ≤ (1 + ‖s‖) ^ i * 3 :=
          mul_le_mul h1 h2 (by positivity) (by positivity)
      _ = 3 * (1 + ‖s‖) ^ i := by ring
  -- Faà di Bruno for `E_s ∘ log` on `Ioi 0`
  have hcomp : ∀ b ≤ i, ‖iteratedFDerivWithin ℝ b (expSep s ∘ Real.log) (Ioi 0) y‖ ≤
      24 * (3 * (1 + ‖s‖) ^ i) * D ^ 4 := by
    intro b hb
    have := norm_iteratedFDerivWithin_comp_le (g := expSep s) (f := Real.log) (n := b) (N := ∞)
      (contDiff_expSep s).contDiffOn hlog (by exact_mod_cast le_top) uniqueDiffOn_univ hUd
      (mapsTo_univ _ _) hy0 (C := 3 * (1 + ‖s‖) ^ i) (D := D)
      (fun j hj ↦ hE j (hj.trans hb))
      (fun j hj1 hjb ↦ hKD j hj1 (by omega) y hyI)
    refine this.trans ?_
    have hfac : (b.factorial : ℝ) ≤ 24 := by
      have : b.factorial ≤ (4 : ℕ).factorial := Nat.factorial_le (by omega)
      exact_mod_cast this.trans (by decide)
    have hDb : D ^ b ≤ D ^ 4 := pow_le_pow_right₀ hD1 (by omega)
    have h3 : 0 ≤ 3 * (1 + ‖s‖) ^ i := by positivity
    exact mul_le_mul (mul_le_mul_of_nonneg_right hfac h3) hDb (by positivity) (by positivity)
  -- Leibniz on `Ioi 0`
  have hprod : psiSep ω₀ s = fun y ↦ (ofRealCLM ∘ ω₀) y * (expSep s ∘ Real.log) y := rfl
  have hwithin := iteratedFDerivWithin_of_isOpen (𝕜 := ℝ) (f := psiSep ω₀ s) i hU hy0
  rw [← hwithin, hprod]
  refine (norm_iteratedFDerivWithin_mul_le (ofRealCLM.contDiff.comp hω₀).contDiffOn
    ((contDiff_expSep s).comp_contDiffOn hlog) hUd hy0 (by exact_mod_cast le_top)).trans ?_
  have hω' : ∀ a ≤ i, ‖iteratedFDerivWithin ℝ a (ofRealCLM ∘ ω₀) (Ioi 0) y‖ ≤ Cω := by
    intro a ha
    rw [iteratedFDerivWithin_of_isOpen a hU hy0]
    exact hCω a (by omega) y
  have hs1 : (1 + ‖s‖) ^ i ≤ (1 + ‖s‖) ^ 4 :=
    pow_le_pow_right₀ (by linarith [norm_nonneg s]) hi
  calc ∑ a ∈ Finset.range (i + 1), (i.choose a : ℝ) *
        ‖iteratedFDerivWithin ℝ a (ofRealCLM ∘ ω₀) (Ioi 0) y‖ *
        ‖iteratedFDerivWithin ℝ (i - a) (expSep s ∘ Real.log) (Ioi 0) y‖
      ≤ ∑ a ∈ Finset.range (i + 1), (i.choose a : ℝ) * Cω * (24 * (3 * (1 + ‖s‖) ^ i) * D ^ 4) := by
        refine Finset.sum_le_sum fun a ha ↦ ?_
        have ha' : a ≤ i := Nat.lt_succ_iff.1 (Finset.mem_range.1 ha)
        gcongr
        · exact hω' a ha'
        · exact hcomp _ (Nat.sub_le _ _)
    _ = (∑ a ∈ Finset.range (i + 1), (i.choose a : ℝ)) * Cω * (24 * 3 * D ^ 4) * (1 + ‖s‖) ^ i := by
        simp only [Finset.sum_mul]
        exact Finset.sum_congr rfl fun a _ ↦ by ring
    _ ≤ 16 * Cω * (24 * 3 * D ^ 4) * (1 + ‖s‖) ^ 4 := by
        have hsum : ∑ a ∈ Finset.range (i + 1), (i.choose a : ℝ) = 2 ^ i := by
          exact_mod_cast Nat.sum_range_choose i
        rw [hsum]
        have h2 : (2 : ℝ) ^ i ≤ 16 := by
          calc (2 : ℝ) ^ i ≤ 2 ^ 4 := pow_le_pow_right₀ (by norm_num) hi
            _ = 16 := by norm_num
        exact mul_le_mul (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h2 hCω0)
          (by positivity)) hs1 (by positivity) (by positivity)

theorem psiSep_eq_cpow (ω₀ : ℝ → ℝ) (s : ℂ) {y : ℝ} (hy : 0 < y) :
    psiSep ω₀ s y = (ω₀ y : ℂ) * (y : ℂ) ^ (s - 1) := by
  unfold psiSep expSep
  rw [Complex.cpow_def_of_ne_zero (by exact_mod_cast hy.ne'), Complex.ofReal_log hy.le, mul_comm (s - 1)]

/-- The separated weight `fSep(x + iζ) = v(e^x) ψ_s(e^x h(ζ))`. -/
noncomputable def fSep (v ω₀ : ℝ → ℝ) (R : ℝ) (s : ℂ) (z : ℂ) : ℂ :=
  (v (Real.exp z.re) : ℂ) * psiSep ω₀ s (gSep R z)

/-- `x ↦ v(e^x)`, as a complex function. -/
noncomputable def vExp (v : ℝ → ℝ) (x : ℝ) : ℂ := (v (Real.exp x) : ℂ)

theorem vExp_eq_zero {v : ℝ → ℝ} (hv : tsupport v ⊆ Icc (1 / 2) 8) {x : ℝ}
    (hx : x ∉ Icc (Real.log (1 / 2)) (Real.log 8)) : vExp v x = 0 := by
  unfold vExp
  rw [image_eq_zero_of_notMem_tsupport (f := v), Complex.ofReal_zero]
  intro h
  have h' := hv h
  apply hx
  constructor
  · rw [← Real.log_exp x]; exact Real.log_le_log (by norm_num) h'.1
  · rw [← Real.log_exp x]; exact Real.log_le_log (Real.exp_pos x) h'.2

theorem tsupport_vExp_subset {v : ℝ → ℝ} (hv : tsupport v ⊆ Icc (1 / 2) 8) :
    tsupport (vExp v) ⊆ Icc (Real.log (1 / 2)) (Real.log 8) := by
  refine closure_minimal (fun x hx ↦ ?_) isClosed_Icc
  by_contra h
  exact hx (vExp_eq_zero hv h)

theorem contDiff_vExp {v : ℝ → ℝ} (hv : ContDiff ℝ ∞ v) : ContDiff ℝ ∞ (vExp v) :=
  ofRealCLM.contDiff.comp (hv.comp Real.contDiff_exp)

theorem fSep_eq (v ω₀ : ℝ → ℝ) (R : ℝ) (s : ℂ) :
    fSep v ω₀ R s = fun z ↦ (vExp v ∘ reCLM) z * (psiSep ω₀ s ∘ gSep R) z := rfl

theorem contDiff_fSep {v ω₀ : ℝ → ℝ} (hv : ContDiff ℝ ∞ v) (hω₀ : ContDiff ℝ ∞ ω₀)
    (hω : tsupport ω₀ ⊆ Icc (1 / 2) 2) (R : ℝ) (s : ℂ) : ContDiff ℝ ∞ (fSep v ω₀ R s) := by
  rw [fSep_eq]
  exact ((contDiff_vExp hv).comp reCLM.contDiff).mul
    ((contDiff_psiSep hω₀ hω s).comp (contDiff_gSep R))

/-- `(1 + 4R) ≤ (1 + R/16) e^{5L}`. -/
theorem one_add_four_mul_le {R : ℝ} (hR : 0 < R) :
    1 + 4 * R ≤ (1 + R / 16) * Real.exp (5 * min R 1) := by
  rcases le_or_gt R 1 with h | h
  · rw [min_eq_left h]
    have h1 : 1 + 5 * R ≤ Real.exp (5 * R) := by linarith [Real.add_one_le_exp (5 * R)]
    nlinarith
  · rw [min_eq_right h.le, mul_one]
    have : (64 : ℝ) ≤ Real.exp 5 := by
      have := Real.add_one_le_exp (5 : ℝ)
      have h2 : Real.exp 5 = Real.exp 1 ^ 5 := by rw [← Real.exp_nat_mul]; norm_num
      rw [h2]
      have : (2.7 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
      calc (64 : ℝ) ≤ 2.7 ^ 5 := by norm_num
        _ ≤ Real.exp 1 ^ 5 := by gcongr
    nlinarith

/-- The box `[log ½, log 8] × [0, 5]` that contains the support of `fSep`. -/
def boxSep : Set ℂ := {z | z.re ∈ Icc (Real.log (1 / 2)) (Real.log 8) ∧ z.im ∈ Icc (0 : ℝ) 5}

theorem measurableSet_boxSep : MeasurableSet boxSep :=
  (measurableSet_Icc.preimage Complex.measurable_re).inter
    (measurableSet_Icc.preimage Complex.measurable_im)

theorem isBounded_boxSep : Bornology.IsBounded boxSep := by
  rw [Metric.isBounded_iff_subset_closedBall 0]
  refine ⟨10, fun z hz ↦ ?_⟩
  rw [Metric.mem_closedBall, dist_zero_right]
  have h1 : |z.re| ≤ 3 := by
    rw [abs_le]
    have := hz.1
    constructor
    · have h2 : Real.log (1 / 2) ≥ -1 := by rw [one_div, Real.log_inv]; linarith [Real.log_two_lt_d9]
      linarith [this.1]
    · have h8 : Real.log 8 ≤ 3 := by
        rw [show (8 : ℝ) = 2 ^ 3 by norm_num, Real.log_pow]; push_cast; linarith [Real.log_two_lt_d9]
      linarith [this.2]
  have h2 : |z.im| ≤ 5 := by rw [abs_le]; constructor <;> linarith [hz.2.1, hz.2.2]
  calc ‖z‖ ≤ |z.re| + |z.im| := Complex.norm_le_abs_re_add_abs_im z
    _ ≤ 10 := by linarith

theorem isCompact_boxSep : IsCompact boxSep :=
  Metric.isCompact_of_isClosed_isBounded
    ((isClosed_Icc.preimage Complex.continuous_re).inter (isClosed_Icc.preimage Complex.continuous_im))
    isBounded_boxSep

theorem volume_boxSep_lt_top : volume boxSep < ⊤ := isBounded_boxSep.measure_lt_top

theorem fSep_eq_zero {v ω₀ : ℝ → ℝ} (hv : tsupport v ⊆ Icc (1 / 2) 8)
    (hω : tsupport ω₀ ⊆ Icc (1 / 2) 2) {R : ℝ} (hR : 0 < R) (s : ℂ) {z : ℂ} (hz : z ∉ boxSep) :
    fSep v ω₀ R s z = 0 := by
  unfold fSep
  by_cases hx : z.re ∈ Icc (Real.log (1 / 2)) (Real.log 8)
  swap
  · have := vExp_eq_zero hv hx
    unfold vExp at this
    rw [this, zero_mul]
  by_cases hg : gSep R z ∈ Icc (1 / 2 : ℝ) 2
  swap
  · rw [psiSep_eq_zero_of_lt hω s hg, mul_zero]
  exfalso
  apply hz
  refine ⟨hx, ?_⟩
  have hex : Real.exp z.re ∈ Icc (1 / 2 : ℝ) 8 := by
    constructor
    · rw [← Real.exp_log (show (0 : ℝ) < 1 / 2 by norm_num)]; exact Real.exp_le_exp.2 hx.1
    · rw [← Real.exp_log (show (0 : ℝ) < 8 by norm_num)]; exact Real.exp_le_exp.2 hx.2
  have hpos := Real.exp_pos z.re
  have hh1 : 1 / 16 ≤ hSep R z.im := by
    have := hg.1
    unfold gSep at this
    by_contra hc
    push Not at hc
    have : Real.exp z.re * hSep R z.im < 8 * (1 / 16) := by
      rcases le_or_gt (hSep R z.im) 0 with h0 | h0
      · nlinarith
      · exact mul_lt_mul' hex.2 hc h0.le (by norm_num)
    linarith
  have hh4 : hSep R z.im ≤ 4 := by
    have := hg.2
    unfold gSep at this
    by_contra hc
    push Not at hc
    have : 1 / 2 * 4 < Real.exp z.re * hSep R z.im :=
      mul_lt_mul' hex.1 hc (by norm_num) hpos
    linarith
  have hL0 : 0 < min R 1 := lt_min hR one_pos
  unfold hSep at hh1 hh4
  rw [le_div_iff₀ hR] at hh1
  rw [div_le_iff₀ hR] at hh4
  constructor
  · by_contra hc
    push Not at hc
    have : Real.exp (min R 1 * z.im) < 1 := Real.exp_lt_one_iff.2 (by nlinarith)
    nlinarith
  · by_contra hc
    push Not at hc
    have h5 := one_add_four_mul_le hR
    have : Real.exp (5 * min R 1) < Real.exp (min R 1 * z.im) :=
      Real.exp_lt_exp.2 (by nlinarith)
    have hR16 : 0 < 1 + R / 16 := by positivity
    nlinarith

/-- **`‖D^j fSep‖ ≤ C (1 + |s|)^4`** for `j ≤ 4`, uniformly in `R > 0` and `0 ≤ Re s ≤ 2`. -/
theorem exists_bound_fSep {v ω₀ : ℝ → ℝ} (hv : ContDiff ℝ ∞ v) (hvs : tsupport v ⊆ Icc (1 / 2) 8)
    (hω₀ : ContDiff ℝ ∞ ω₀) (hω : tsupport ω₀ ⊆ Icc (1 / 2) 2) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ R : ℝ, 0 < R → ∀ s : ℂ, 0 ≤ s.re → s.re ≤ 2 → ∀ j ≤ 4, ∀ z,
      ‖iteratedFDeriv ℝ j (fSep v ω₀ R s) z‖ ≤ C * (1 + ‖s‖) ^ 4 := by
  have hvc : HasCompactSupport (vExp v) :=
    HasCompactSupport.intro isCompact_Icc fun x hx ↦ vExp_eq_zero hvs hx
  obtain ⟨Cv, hCv0, hCv⟩ := hvc.exists_bound_iteratedFDeriv (contDiff_vExp hv) 4
  obtain ⟨Cψ, hCψ0, hCψ⟩ := exists_bound_psiSep hω₀ hω
  refine ⟨16 * (Cv * (24 * Cψ * 80 ^ 4)), by positivity, ?_⟩
  intro R hR s hs0 hs2 j hj z
  set A := vExp v ∘ reCLM
  set B := psiSep ω₀ s ∘ gSep R
  have hA : ContDiff ℝ ∞ A := (contDiff_vExp hv).comp reCLM.contDiff
  have hB : ContDiff ℝ ∞ B := (contDiff_psiSep hω₀ hω s).comp (contDiff_gSep R)
  have hS1 : 0 ≤ (1 + ‖s‖) ^ 4 := by positivity
  have hterm : ∀ a b, a ≤ 4 → b ≤ 4 →
      ‖iteratedFDeriv ℝ a A z‖ * ‖iteratedFDeriv ℝ b B z‖ ≤
        Cv * (24 * Cψ * 80 ^ 4 * (1 + ‖s‖) ^ 4) := by
    intro a b ha hb
    by_cases hAz : iteratedFDeriv ℝ a A z = 0
    · rw [hAz, norm_zero, zero_mul]; positivity
    by_cases hBz : iteratedFDeriv ℝ b B z = 0
    · rw [hBz, norm_zero, mul_zero]; positivity
    have hzA : z ∈ tsupport A := support_iteratedFDeriv_subset a hAz
    have hzB : z ∈ tsupport B := support_iteratedFDeriv_subset b hBz
    have hx : z.re ∈ Icc (Real.log (1 / 2)) (Real.log 8) :=
      tsupport_vExp_subset hvs (tsupport_comp_subset_preimage (vExp v) reCLM.continuous hzA)
    have hg : gSep R z ∈ Icc (1 / 2 : ℝ) 2 :=
      tsupport_psiSep_subset hω s
        (tsupport_comp_subset_preimage (psiSep ω₀ s) (contDiff_gSep R).continuous hzB)
    have hex : Real.exp z.re ∈ Icc (1 / 2 : ℝ) 8 := by
      constructor
      · rw [← Real.exp_log (show (0 : ℝ) < 1 / 2 by norm_num)]; exact Real.exp_le_exp.2 hx.1
      · rw [← Real.exp_log (show (0 : ℝ) < 8 by norm_num)]; exact Real.exp_le_exp.2 hx.2
    have hpos := Real.exp_pos z.re
    have hh0 : 0 ≤ hSep R z.im := by
      have := hg.1
      unfold gSep at this
      by_contra hc
      push Not at hc
      nlinarith
    have hh4 : hSep R z.im ≤ 4 := by
      have := hg.2
      unfold gSep at this
      by_contra hc
      push Not at hc
      have : 1 / 2 * 4 < Real.exp z.re * hSep R z.im :=
        mul_lt_mul' hex.1 hc (by norm_num) hpos
      linarith
    have hAb : ‖iteratedFDeriv ℝ a A z‖ ≤ Cv :=
      (norm_iteratedFDeriv_comp_reCLM_le (contDiff_vExp hv) a z).trans (hCv a ha _)
    have hBb : ‖iteratedFDeriv ℝ b B z‖ ≤ 24 * Cψ * 80 ^ 4 * (1 + ‖s‖) ^ 4 := by
      have := norm_iteratedFDeriv_comp_le (n := b) (N := ∞) (contDiff_psiSep hω₀ hω s)
        (contDiff_gSep R) (by exact_mod_cast le_top) z (C := Cψ * (1 + ‖s‖) ^ 4) (D := 80)
        (fun i hi ↦ hCψ s hs0 hs2 i (hi.trans hb) _)
        (fun i hi1 _ ↦ norm_iteratedFDeriv_gSep_le hR hex.2 hh0 hh4 hi1)
      refine this.trans ?_
      have hfac : (b.factorial : ℝ) ≤ 24 := by
        have : b.factorial ≤ (4 : ℕ).factorial := Nat.factorial_le hb
        exact_mod_cast this.trans (by decide)
      have h80 : (80 : ℝ) ^ b ≤ 80 ^ 4 := pow_le_pow_right₀ (by norm_num) hb
      have hC : 0 ≤ Cψ * (1 + ‖s‖) ^ 4 := by positivity
      calc (b.factorial : ℝ) * (Cψ * (1 + ‖s‖) ^ 4) * 80 ^ b
          ≤ 24 * (Cψ * (1 + ‖s‖) ^ 4) * 80 ^ 4 :=
            mul_le_mul (mul_le_mul_of_nonneg_right hfac hC) h80 (by positivity) (by positivity)
        _ = 24 * Cψ * 80 ^ 4 * (1 + ‖s‖) ^ 4 := by ring
    exact mul_le_mul hAb hBb (norm_nonneg _) hCv0
  rw [fSep_eq]
  refine (norm_iteratedFDeriv_mul_le hA hB z (by exact_mod_cast le_top)).trans ?_
  calc ∑ a ∈ Finset.range (j + 1), (j.choose a : ℝ) * ‖iteratedFDeriv ℝ a A z‖ *
        ‖iteratedFDeriv ℝ (j - a) B z‖
      ≤ ∑ a ∈ Finset.range (j + 1), (j.choose a : ℝ) * (Cv * (24 * Cψ * 80 ^ 4 * (1 + ‖s‖) ^ 4)) := by
        refine Finset.sum_le_sum fun a ha ↦ ?_
        have ha' : a ≤ j := Nat.lt_succ_iff.1 (Finset.mem_range.1 ha)
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left (hterm a (j - a) (ha'.trans hj) ((Nat.sub_le _ _).trans hj))
          (by positivity)
    _ = 2 ^ j * (Cv * (24 * Cψ * 80 ^ 4 * (1 + ‖s‖) ^ 4)) := by
        rw [← Finset.sum_mul]
        congr 1
        exact_mod_cast Nat.sum_range_choose j
    _ ≤ 16 * (Cv * (24 * Cψ * 80 ^ 4 * (1 + ‖s‖) ^ 4)) := by
        have : (2 : ℝ) ^ j ≤ 16 := by
          calc (2 : ℝ) ^ j ≤ 2 ^ 4 := pow_le_pow_right₀ (by norm_num) hj
            _ = 16 := by norm_num
        exact mul_le_mul_of_nonneg_right this (by positivity)
    _ = 16 * (Cv * (24 * Cψ * 80 ^ 4)) * (1 + ‖s‖) ^ 4 := by ring

/-- **Lemma 5.2′ (the analytic content)**: the separated weight `fSep` is smooth, vanishes off
the fixed box `boxSep`, equals the inverse Fourier transform of its Fourier transform, and
`(1 + ‖w‖)^4 |𝓕 fSep(w)| ≤ C (1 + |s|)^4`, uniformly in `R > 0` and `0 ≤ Re s ≤ 2`. -/
theorem separation {v ω₀ : ℝ → ℝ} (hv : ContDiff ℝ ∞ v) (hvs : tsupport v ⊆ Icc (1 / 2) 8)
    (hω₀ : ContDiff ℝ ∞ ω₀) (hω : tsupport ω₀ ⊆ Icc (1 / 2) 2) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ R : ℝ, 0 < R → ∀ s : ℂ, 0 ≤ s.re → s.re ≤ 2 →
      Integrable (𝓕 (fSep v ω₀ R s)) ∧
      (∀ z, fSep v ω₀ R s z = ∫ w, 𝐞 (inner ℝ w z) • 𝓕 (fSep v ω₀ R s) w) ∧
      ∀ w, (1 + ‖w‖) ^ 4 * ‖𝓕 (fSep v ω₀ R s) w‖ ≤ C * (1 + ‖s‖) ^ 4 := by
  obtain ⟨C, hC0, hC⟩ := exists_bound_fSep hv hvs hω₀ hω
  refine ⟨136 * (5 * (volume.real boxSep * C)), by positivity, fun R hR s hs0 hs2 ↦ ?_⟩
  have hcs : HasCompactSupport (fSep v ω₀ R s) :=
    HasCompactSupport.intro isCompact_boxSep fun z hz ↦ fSep_eq_zero hvs hω hR s hz
  have hcd := contDiff_fSep hv hω₀ hω R s
  obtain ⟨hint, hinv⟩ := fourier_inversion_of_compact hcs hcd
  refine ⟨hint, hinv, fun w ↦ (one_add_norm_pow_mul_norm_fourier_le hcs hcd w).trans ?_⟩
  have hts : tsupport (fSep v ω₀ R s) ⊆ boxSep :=
    closure_minimal (fun z hz ↦ by_contra fun h ↦ hz (fSep_eq_zero hvs hω hR s h))
      ((isClosed_Icc.preimage Complex.continuous_re).inter
        (isClosed_Icc.preimage Complex.continuous_im))
  have hj : ∀ j ∈ Finset.range 5, ∫ u, ‖iteratedFDeriv ℝ j (fSep v ω₀ R s) u‖ ≤
      volume.real boxSep * (C * (1 + ‖s‖) ^ 4) := fun j hj5 ↦
    integral_norm_le_of_support measurableSet_boxSep volume_boxSep_lt_top
      (fun z ↦ hC R hR s hs0 hs2 j (Nat.lt_succ_iff.1 (Finset.mem_range.1 hj5)) z)
      (fun z hz ↦ Function.notMem_support.1 fun h ↦ hz (hts (support_iteratedFDeriv_subset j h)))
  calc 136 * ∑ j ∈ Finset.range 5, ∫ u, ‖iteratedFDeriv ℝ j (fSep v ω₀ R s) u‖
      ≤ 136 * ∑ _j ∈ Finset.range 5, volume.real boxSep * (C * (1 + ‖s‖) ^ 4) := by
        gcongr with j hj5
        exact hj j hj5
    _ = 136 * (5 * (volume.real boxSep * C)) * (1 + ‖s‖) ^ 4 := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        push_cast
        ring

/-- The point `x + iζ` attached to `(m₁, m₂)`: `x = log(m₂/M)` and
`ζ = (log(m₁/m₂) - log(1 + R/16))/L`, with `R = V/M` and `L = min(R, 1)`. -/
noncomputable def ptSep (M V m₁ m₂ : ℝ) : ℂ :=
  ⟨Real.log (m₂ / M), (Real.log (m₁ / m₂) - Real.log (1 + V / M / 16)) / min (V / M) 1⟩

/-- **The separated weight at `(m₁, m₂)`**: `fSep(ptSep) = v(m₂/M) ψ_s((m₁ - m₂)/V)`, and
`ψ_s(y) = ω₀(y) y^{s-1}` for `y > 0` (`psiSep_eq_cpow`). -/
theorem fSep_ptSep (v ω₀ : ℝ → ℝ) (s : ℂ) {M V m₁ m₂ : ℝ} (hM : 0 < M) (hV : 0 < V)
    (h₁ : 0 < m₁) (h₂ : 0 < m₂) :
    fSep v ω₀ (V / M) s (ptSep M V m₁ m₂) = (v (m₂ / M) : ℂ) * psiSep ω₀ s ((m₁ - m₂) / V) := by
  have hR : 0 < V / M := div_pos hV hM
  have hL : 0 < min (V / M) 1 := lt_min hR one_pos
  have hre : (ptSep M V m₁ m₂).re = Real.log (m₂ / M) := rfl
  have him : (ptSep M V m₁ m₂).im =
      (Real.log (m₁ / m₂) - Real.log (1 + V / M / 16)) / min (V / M) 1 := rfl
  have hexp : Real.exp (Real.log (m₂ / M)) = m₂ / M := Real.exp_log (div_pos h₂ hM)
  have hc : 0 < 1 + V / M / 16 := by positivity
  have hE : (1 + V / M / 16) * Real.exp (min (V / M) 1 *
      ((Real.log (m₁ / m₂) - Real.log (1 + V / M / 16)) / min (V / M) 1)) = m₁ / m₂ := by
    rw [mul_div_cancel₀ _ hL.ne', Real.exp_sub, Real.exp_log (div_pos h₁ h₂), Real.exp_log hc]
    field_simp
  unfold fSep gSep hSep
  rw [hre, him, hexp, hE]
  congr 2
  field_simp

end Young.Hybrid
