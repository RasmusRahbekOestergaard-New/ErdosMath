/-
Copyright 2026 Rasmus Rahbek Østergaard and contributors. Licensed under the Apache License 2.0.
-/
import Mathlib
import Young.Hybrid.SmoothWeight
import Young.Hybrid.ZSeries
import Young.Hybrid.ContourShift

/-!
# The Mellin step of Proposition 5.3 (blueprint, stage 7)

For the smooth weight `w` (supported in `(1/4, 2)`), a Dirichlet series `Z(s) = Σ aₙ n^{-s}` with a
simple pole at `s = 1` (`Z = E/(s-1) + F` with `E`, `F` holomorphic on `Re s > 0`) and polynomial
growth on vertical lines, `mellin_shift` gives, for `X > 0` and `0 < ε < 1`,
`Σ aₙ w(n/X) = w̃(1) X E(1) + (1/2π) ∫ w̃(ε + it) X^{ε+it} Z(ε + it) dt`.

The ingredients are the decay `w̃(σ + it) ≪ (1 + |t|)^{-3}` (three integrations by parts,
`norm_mellinW_le`), Mellin inversion on `Re s = 2`, the interchange of sum and integral, and the
contour shift of stage 6. `mellin_shift_zCont` specialises it to `Z_{c,d}` of Lemma 5.1.
-/

open MeasureTheory Set Complex Filter Topology intervalIntegral

namespace Young.Hybrid

/-- The `j`-th derivative of the weight, as a complex-valued function. -/
noncomputable def wDer (w : YWeight) (j : ℕ) (u : ℝ) : ℂ := ((iteratedDeriv j w.w u : ℝ) : ℂ)

theorem hasDerivAt_wDer (w : YWeight) (j : ℕ) (u : ℝ) :
    HasDerivAt (wDer w j) (wDer w (j + 1) u) u := by
  have h : Differentiable ℝ (iteratedDeriv j w.w) :=
    w.smooth.differentiable_iteratedDeriv j (by exact_mod_cast ENat.natCast_lt_top j)
  have := (h u).hasDerivAt.ofReal_comp
  rw [← iteratedDeriv_succ] at this
  exact this

theorem continuous_wDer (w : YWeight) (j : ℕ) : Continuous (wDer w j) :=
  continuous_iff_continuousAt.2 fun u ↦ (hasDerivAt_wDer w j u).continuousAt

theorem tsupport_w_subset (w : YWeight) : tsupport w.w ⊆ Icc (1 / 4) 2 :=
  closure_minimal (fun x hx ↦ ⟨(w.supp x hx).1.le, (w.supp x hx).2.le⟩) isClosed_Icc

theorem wDer_eq_zero (w : YWeight) (j : ℕ) {u : ℝ} (hu : u ∉ Icc (1 / 4 : ℝ) 2) :
    wDer w j u = 0 := by
  have h : u ∉ Function.support (iteratedFDeriv ℝ j w.w) :=
    fun h ↦ hu (tsupport_w_subset w (support_iteratedFDeriv_subset j h))
  rw [Function.notMem_support] at h
  simp [wDer, iteratedDeriv_eq_iteratedFDeriv, h]

/-- The Mellin transform `w̃(s) = ∫₀^∞ w(u) u^{s-1} du`. -/
noncomputable def mellinW (w : YWeight) (s : ℂ) : ℂ := mellin (fun u ↦ (w.w u : ℂ)) s

/-- `I_j(s) = ∫_{1/8}^{4} u^{s+j-1} w^{(j)}(u) du`. -/
noncomputable def mellinI (w : YWeight) (j : ℕ) (s : ℂ) : ℂ :=
  ∫ u in (1 / 8 : ℝ)..4, (u : ℂ) ^ (s + j - 1) * wDer w j u

theorem mellinW_eq (w : YWeight) (s : ℂ) : mellinW w s = mellinI w 0 s := by
  rw [mellinW, mellin, mellinI, intervalIntegral.integral_of_le (by norm_num)]
  rw [setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioi
    (fun x (hx : x ∈ Ioc (1 / 8 : ℝ) 4) ↦ (by linarith [hx.1] : (0 : ℝ) < x))]
  · refine setIntegral_congr_fun measurableSet_Ioc fun u _ ↦ ?_
    simp [wDer, smul_eq_mul]
  · intro x hx
    have : x ∉ Icc (1 / 4 : ℝ) 2 := fun h ↦ hx.2 ⟨by linarith [h.1], by linarith [h.2]⟩
    have h0 := wDer_eq_zero w 0 this
    simp only [wDer, iteratedDeriv_zero, ofReal_eq_zero] at h0
    simp [h0]

theorem continuousOn_ofReal_cpow (c : ℂ) :
    ContinuousOn (fun u : ℝ ↦ (u : ℂ) ^ c) (Icc (1 / 8) 4) := fun u hu ↦ by
  have hu0 : (0 : ℝ) < u := by linarith [hu.1]
  exact (continuous_ofReal.continuousAt.cpow continuousAt_const
    (ofReal_mem_slitPlane.2 hu0)).continuousWithinAt

theorem continuousOn_mellinI_integrand (w : YWeight) (j : ℕ) (c : ℂ) :
    ContinuousOn (fun u : ℝ ↦ (u : ℂ) ^ c * wDer w j u) (Icc (1 / 8) 4) :=
  (continuousOn_ofReal_cpow c).mul (continuous_wDer w j).continuousOn

theorem mellinI_succ (w : YWeight) (j : ℕ) {s : ℂ} (hs : s + j ≠ 0) :
    mellinI w j s = -(1 / (s + j)) * mellinI w (j + 1) s := by
  have hb : ∀ x ∈ uIcc (1 / 8 : ℝ) 4, 0 < x := fun x hx ↦ by
    rw [uIcc_of_le (by norm_num)] at hx; linarith [hx.1]
  have key := intervalIntegral.integral_mul_deriv_eq_deriv_mul (a := (1 / 8 : ℝ)) (b := 4)
    (u := wDer w j) (u' := wDer w (j + 1))
    (v := fun y : ℝ ↦ (y : ℂ) ^ (s + j - 1 + 1) / (s + j - 1 + 1))
    (v' := fun y : ℝ ↦ (y : ℂ) ^ (s + j - 1))
    (fun x _ ↦ hasDerivAt_wDer w j x)
    (fun x hx ↦ hasDerivAt_ofReal_cpow_const' (hb x hx).ne' (by
      intro h; apply hs; linear_combination h))
    ((continuous_wDer w (j + 1)).intervalIntegrable _ _)
    (by
      apply ContinuousOn.intervalIntegrable
      rw [uIcc_of_le (by norm_num)]
      exact continuousOn_ofReal_cpow _)
  rw [wDer_eq_zero w j (by norm_num), wDer_eq_zero w j (by norm_num)] at key
  simp only [zero_mul, sub_zero, zero_sub, sub_add_cancel] at key
  have e1 : mellinI w j s = ∫ u in (1 / 8 : ℝ)..4, wDer w j u * (u : ℂ) ^ (s + j - 1) :=
    intervalIntegral.integral_congr fun u _ ↦ mul_comm _ _
  rw [e1, key, mellinI, ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_neg]
  refine intervalIntegral.integral_congr fun u _ ↦ ?_
  push_cast
  field_simp
  ring_nf

theorem norm_le_norm_add_nat {s : ℂ} (hs : 0 ≤ s.re) (j : ℕ) : ‖s‖ ≤ ‖s + j‖ := by
  rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), Complex.sq_norm, Complex.sq_norm,
    normSq_apply, normSq_apply]
  simp only [add_re, natCast_re, add_im, natCast_im, add_zero]
  have : (0 : ℝ) ≤ j := j.cast_nonneg
  nlinarith

theorem mellinW_eq_three (w : YWeight) {s : ℂ} (hs : 0 < s.re) :
    mellinW w s = -(1 / (s * (s + 1) * (s + 2))) * mellinI w 3 s := by
  have h0 : s ≠ 0 := fun h ↦ by simp [h] at hs
  have h1 : s + 1 ≠ 0 := fun h ↦ by
    have := congrArg Complex.re h; simp at this; linarith
  have h2 : s + 2 ≠ 0 := fun h ↦ by
    have := congrArg Complex.re h; simp at this; linarith
  rw [mellinW_eq, mellinI_succ w 0 (by simpa using h0), mellinI_succ w 1 (by simpa using h1),
    mellinI_succ w 2 (by simpa using h2)]
  push_cast
  rw [add_zero]
  field_simp

theorem exists_bound_mellinI_three (w : YWeight) :
    ∃ K, ∀ s : ℂ, 0 ≤ s.re → s.re ≤ 2 → ‖mellinI w 3 s‖ ≤ K := by
  obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (continuous_wDer w 3).continuousOn (s := Icc (1 / 8 : ℝ) 4)
  refine ⟨(4 : ℝ) ^ (4 : ℝ) * B * |4 - 1 / 8|, fun s hs0 hs2 ↦ ?_⟩
  refine intervalIntegral.norm_integral_le_of_norm_le_const fun x hx ↦ ?_
  rw [uIoc_of_le (by norm_num)] at hx
  have hx0 : 0 < x := by linarith [hx.1]
  have hxI : x ∈ Icc (1 / 8 : ℝ) 4 := ⟨hx.1.le, hx.2⟩
  rw [norm_mul, norm_cpow_eq_rpow_re_of_pos hx0]
  have hre : (s + ((3 : ℕ) : ℂ) - 1).re = s.re + 2 := by simp; ring
  rw [hre]
  have h1 : x ^ (s.re + 2) ≤ (4 : ℝ) ^ (4 : ℝ) :=
    (Real.rpow_le_rpow hx0.le hx.2 (by linarith)).trans
      (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith))
  exact mul_le_mul h1 (hB x hxI) (norm_nonneg _) (by positivity)

/-- Decay of the Mellin transform: `|w̃(σ + it)| (1 + |t|)³ ≤ K` for `ε ≤ σ ≤ 2`. -/
theorem norm_mellinW_le (w : YWeight) {ε : ℝ} (hε : 0 < ε) :
    ∃ K, ∀ s : ℂ, ε ≤ s.re → s.re ≤ 2 → ‖mellinW w s‖ * (1 + |s.im|) ^ 3 ≤ K := by
  obtain ⟨K₀, hK₀⟩ := exists_bound_mellinI_three w
  refine ⟨(1 / ε + 1) ^ 3 * K₀, fun s hs1 hs2 ↦ ?_⟩
  have hs0 : 0 < s.re := by linarith
  have hn : 0 < ‖s‖ := lt_of_lt_of_le hs0 (re_le_norm s)
  have hA : ‖mellinW w s‖ * ‖s‖ ^ 3 ≤ K₀ := by
    have hprod : ‖s‖ ^ 3 ≤ ‖s * (s + 1) * (s + 2)‖ := by
      rw [norm_mul, norm_mul, pow_three, ← mul_assoc]
      have e1 := norm_le_norm_add_nat hs0.le 1
      have e2 := norm_le_norm_add_nat hs0.le 2
      push_cast at e1 e2
      exact mul_le_mul (mul_le_mul_of_nonneg_left e1 (norm_nonneg _)) e2 (norm_nonneg _)
        (by positivity)
    have hpos : 0 < ‖s * (s + 1) * (s + 2)‖ := lt_of_lt_of_le (by positivity) hprod
    calc ‖mellinW w s‖ * ‖s‖ ^ 3 ≤ ‖mellinW w s‖ * ‖s * (s + 1) * (s + 2)‖ :=
          mul_le_mul_of_nonneg_left hprod (norm_nonneg _)
      _ = ‖mellinI w 3 s‖ := by
          rw [mellinW_eq_three w hs0, norm_mul, norm_neg, norm_div, norm_one]
          field_simp
      _ ≤ K₀ := hK₀ s hs0.le hs2
  have hB : 1 + |s.im| ≤ (1 / ε + 1) * ‖s‖ := by
    have h1 : 1 ≤ ‖s‖ / ε := by rw [le_div_iff₀ hε]; linarith [re_le_norm s]
    have h2 := abs_im_le_norm s
    have : (1 / ε + 1) * ‖s‖ = ‖s‖ / ε + ‖s‖ := by field_simp
    linarith
  calc ‖mellinW w s‖ * (1 + |s.im|) ^ 3 ≤ ‖mellinW w s‖ * ((1 / ε + 1) * ‖s‖) ^ 3 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hB 3) (norm_nonneg _)
    _ = (1 / ε + 1) ^ 3 * (‖mellinW w s‖ * ‖s‖ ^ 3) := by ring
    _ ≤ (1 / ε + 1) ^ 3 * K₀ := mul_le_mul_of_nonneg_left hA (by positivity)

theorem w_eq_zero_of_notMem (w : YWeight) {u : ℝ} (hu : u ∉ Ioo (1 / 4 : ℝ) 2) : w.w u = 0 := by
  by_contra h
  exact hu (w.supp u h)

/-- `w̃` is entire. -/
theorem differentiable_mellinW (w : YWeight) : Differentiable ℂ (mellinW w) := by
  intro s
  have hc : Continuous fun u : ℝ ↦ (w.w u : ℂ) := continuous_ofReal.comp w.smooth.continuous
  refine mellin_differentiableAt_of_isBigO_rpow (a := s.re + 1) (b := s.re - 1)
    (hc.continuousOn.locallyIntegrableOn measurableSet_Ioi) ?_ (by linarith) ?_ (by linarith)
  · refine (Asymptotics.isBigO_zero _ _).congr' ?_ EventuallyEq.rfl
    filter_upwards [eventually_ge_atTop (2 : ℝ)] with u hu
    rw [w_eq_zero_of_notMem w (fun h ↦ by linarith [h.2])]; simp
  · refine (Asymptotics.isBigO_zero _ _).congr' ?_ EventuallyEq.rfl
    filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 / 4 by norm_num)] with u hu
    rw [w_eq_zero_of_notMem w (fun h ↦ by linarith [h.1, hu.2])]; simp

theorem mellinConvergent_w (w : YWeight) (s : ℂ) :
    MellinConvergent (fun u ↦ (w.w u : ℂ)) s := by
  have h1 : IntegrableOn (fun t : ℝ ↦ (t : ℂ) ^ (s - 1) • (w.w t : ℂ)) (Icc (1 / 8) 4) := by
    refine ContinuousOn.integrableOn_Icc ?_
    simpa [wDer, smul_eq_mul] using continuousOn_mellinI_integrand w 0 (s - 1)
  refine h1.of_forall_sdiff_eq_zero measurableSet_Ioi fun x hx ↦ ?_
  have : x ∉ Ioo (1 / 4 : ℝ) 2 := fun h ↦ hx.2 ⟨by linarith [h.1], by linarith [h.2]⟩
  simp [w_eq_zero_of_notMem w this]

/-- A continuous function with `|g(y)| (1 + |y|)^p ≤ K`, `p ≥ 2`, is integrable on `ℝ`. -/
theorem integrable_of_decay {g : ℝ → ℂ} (hg : Continuous g) {K : ℝ} {p : ℕ} (hp : 2 ≤ p)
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

theorem verticalIntegrable_mellinW (w : YWeight) {σ : ℝ} (hσ : 0 < σ) (hσ2 : σ ≤ 2) :
    VerticalIntegrable (mellinW w) σ := by
  obtain ⟨K, hK⟩ := norm_mellinW_le w hσ
  refine integrable_of_decay (K := K) (p := 3)
    ((differentiable_mellinW w).continuous.comp (by fun_prop)) (by norm_num) fun y ↦ ?_
  have := hK (σ + y * I) (by simp) (by simpa using hσ2)
  simpa using this

/-- Mellin inversion for the weight on the line `Re s = σ`. -/
theorem w_eq_mellinInv (w : YWeight) {σ : ℝ} (hσ : 0 < σ) (hσ2 : σ ≤ 2) {x : ℝ} (hx : 0 < x) :
    (w.w x : ℂ) = 1 / (2 * Real.pi) * ∫ y : ℝ, (x : ℂ) ^ (-(σ + y * I)) * mellinW w (σ + y * I) := by
  have := mellinInv_mellin_eq σ (fun u ↦ (w.w u : ℂ)) hx (mellinConvergent_w w σ)
    (verticalIntegrable_mellinW w hσ hσ2)
    (continuous_ofReal.comp w.smooth.continuous).continuousAt
  rw [← this, mellinInv]
  simp [mellinW, smul_eq_mul]

theorem div_cpow_neg {n X : ℝ} (hn : 0 ≤ n) (hX : 0 < X) (s : ℂ) :
    (((n / X : ℝ)) : ℂ) ^ (-s) = (n : ℂ) ^ (-s) * (X : ℂ) ^ s := by
  rw [div_eq_mul_inv, ofReal_mul, mul_cpow_ofReal_nonneg hn (inv_nonneg.2 hX.le),
    ofReal_inv, inv_cpow_ofReal_nonneg hX.le]
  congr 1
  rw [cpow_neg, inv_inv]

/-- The `n`-th term of the interchanged sum on the line `Re s = 2`. -/
noncomputable def lineTerm (w : YWeight) (X : ℝ) (a : ℕ → ℂ) (n : ℕ) (y : ℝ) : ℂ :=
  a n * (n : ℂ) ^ (-((2 : ℝ) + y * I)) *
    (1 / (2 * Real.pi) * ((X : ℂ) ^ ((2 : ℝ) + y * I) * mellinW w ((2 : ℝ) + y * I)))

theorem norm_lineTerm (w : YWeight) {X : ℝ} (hX : 0 < X) (a : ℕ → ℂ) (n : ℕ) (y : ℝ) :
    ‖lineTerm w X a n y‖ = ‖a n‖ * (n : ℝ) ^ (-2 : ℝ) * X ^ (2 : ℝ) / (2 * Real.pi) *
      ‖mellinW w ((2 : ℝ) + y * I)‖ := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have h0 : -((2 : ℝ) + y * I : ℂ) ≠ 0 := fun h ↦ by
      have := congrArg Complex.re h; simp at this
    simp only [lineTerm, Nat.cast_zero, zero_cpow h0, mul_zero, zero_mul, norm_zero,
      Real.zero_rpow (by norm_num : (-2 : ℝ) ≠ 0), zero_div]
  · rw [lineTerm, norm_mul, norm_mul, norm_mul, norm_mul, norm_natCast_cpow_of_pos hn,
      norm_cpow_eq_rpow_re_of_pos hX, norm_div, norm_one]
    simp only [neg_re, add_re, ofReal_re, mul_re, ofReal_im, I_re, I_im, mul_zero, mul_one,
      sub_self, add_zero]
    rw [norm_mul, Complex.norm_two, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos Real.pi_pos]
    ring

theorem integral_lineTerm (w : YWeight) {X : ℝ} (hX : 0 < X) (a : ℕ → ℂ) (n : ℕ) :
    ∫ y, lineTerm w X a n y = a n * w.w (n / X) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have h0 : ∀ y : ℝ, -((2 : ℝ) + y * I : ℂ) ≠ 0 := fun y h ↦ by
      have := congrArg Complex.re h; simp at this
    simp only [lineTerm, Nat.cast_zero, zero_cpow (h0 _), mul_zero, zero_mul, integral_zero,
      zero_div, w_eq_zero_of_notMem w (by norm_num : (0 : ℝ) ∉ Ioo (1 / 4) 2), ofReal_zero]
  · have hx : 0 < (n : ℝ) / X := div_pos (by exact_mod_cast hn) hX
    rw [w_eq_mellinInv w (by norm_num : (0 : ℝ) < 2) le_rfl hx, ← MeasureTheory.integral_const_mul,
      ← MeasureTheory.integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
    simp only [lineTerm]
    rw [div_cpow_neg (Nat.cast_nonneg n) hX]
    push_cast
    ring

theorem integrable_lineTerm (w : YWeight) {X : ℝ} (hX : 0 < X) (a : ℕ → ℂ) (n : ℕ) :
    Integrable (lineTerm w X a n) := by
  have hM := verticalIntegrable_mellinW w (by norm_num : (0 : ℝ) < 2) le_rfl
  have hcont : Continuous (lineTerm w X a n) := by
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · have h0 : ∀ y : ℝ, -((2 : ℝ) + y * I : ℂ) ≠ 0 := fun y h ↦ by
        have := congrArg Complex.re h; simp at this
      have : lineTerm w X a 0 = fun _ ↦ 0 := funext fun y ↦ by
        simp only [lineTerm, Nat.cast_zero, zero_cpow (h0 y), mul_zero, zero_mul]
      rw [this]; exact continuous_const
    · have hn' : (n : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
      have hX' : (X : ℂ) ≠ 0 := by exact_mod_cast hX.ne'
      unfold lineTerm
      refine (continuous_const.mul (Continuous.const_cpow (by fun_prop) (Or.inl hn'))).mul
        (continuous_const.mul ((Continuous.const_cpow (by fun_prop) (Or.inl hX')).mul
          ((differentiable_mellinW w).continuous.comp (by fun_prop))))
  obtain ⟨K, hK⟩ := norm_mellinW_le w (by norm_num : (0 : ℝ) < 2)
  refine integrable_of_decay (K := ‖a n‖ * (n : ℝ) ^ (-2 : ℝ) * X ^ (2 : ℝ) / (2 * Real.pi) * K)
    (p := 3) hcont (by norm_num) fun y ↦ ?_
  rw [norm_lineTerm w hX, mul_assoc]
  have := hK ((2 : ℝ) + y * I) (by simp) (by simp)
  simp only [add_im, ofReal_im, mul_im, ofReal_re, I_im, mul_one, I_re, mul_zero, add_zero,
    zero_add] at this
  exact mul_le_mul_of_nonneg_left this (by positivity)

/-- Mellin inversion and interchange: `Σ aₙ w(n/X) = (1/2π) ∫ w̃(2+iy) X^{2+iy} Z(2+iy) dy`. -/
theorem hasSum_line (w : YWeight) {X : ℝ} (hX : 0 < X) {a : ℕ → ℂ} {Z : ℂ → ℂ}
    (hsum : ∀ y : ℝ, HasSum (fun n ↦ a n * (n : ℂ) ^ (-((2 : ℝ) + y * I))) (Z ((2 : ℝ) + y * I)))
    (hnorm : Summable fun n : ℕ ↦ ‖a n‖ * (n : ℝ) ^ (-2 : ℝ)) :
    HasSum (fun n ↦ a n * w.w (n / X))
      (1 / (2 * Real.pi) * ∫ y : ℝ, mellinW w ((2 : ℝ) + y * I) * (X : ℂ) ^ ((2 : ℝ) + y * I) *
        Z ((2 : ℝ) + y * I)) := by
  have hM := verticalIntegrable_mellinW w (by norm_num : (0 : ℝ) < 2) le_rfl
  have h := hasSum_integral_of_summable_integral_norm (F := lineTerm w X a)
    (integrable_lineTerm w hX a) (by
      have hs : Summable fun n : ℕ ↦ ‖a n‖ * (n : ℝ) ^ (-2 : ℝ) * X ^ (2 : ℝ) / (2 * Real.pi) *
          ∫ y : ℝ, ‖mellinW w ((2 : ℝ) + y * I)‖ :=
        ((hnorm.mul_right (X ^ (2 : ℝ))).div_const (2 * Real.pi)).mul_right _
      refine hs.congr fun n ↦ ?_
      rw [← MeasureTheory.integral_const_mul]
      exact integral_congr_ae (Eventually.of_forall fun y ↦ (norm_lineTerm w hX a n y).symm))
  simp_rw [integral_lineTerm w hX] at h
  convert h using 1
  rw [← MeasureTheory.integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
  simp only [lineTerm]
  rw [((hsum y).mul_right _).tsum_eq]
  ring

/-- Integrability from decay away from `[-1, 1]`. -/
theorem integrable_of_decay' {g : ℝ → ℂ} (hg : Continuous g) {K : ℝ} {p : ℕ} (hp : 2 ≤ p)
    (h : ∀ y, 1 ≤ |y| → ‖g y‖ * (1 + |y|) ^ p ≤ K) : Integrable g := by
  obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Icc (-1 : ℝ) 1)
    (f := fun y ↦ ‖g y‖ * (1 + |y|) ^ p) (by fun_prop)
  refine integrable_of_decay hg (K := max K B) hp fun y ↦ ?_
  by_cases hy : 1 ≤ |y|
  · exact (h y hy).trans (le_max_left _ _)
  · push Not at hy
    have := hB y ⟨by linarith [neg_abs_le y], by linarith [le_abs_self y]⟩
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)] at this
    exact this.trans (le_max_right _ _)

theorem rpow_le_add_rpow {X σ ε : ℝ} (hX : 0 < X) (h1 : ε ≤ σ) (h2 : σ ≤ 2) :
    X ^ σ ≤ X ^ ε + X ^ (2 : ℝ) := by
  rcases le_total 1 X with h | h
  · have := Real.rpow_le_rpow_of_exponent_le h h2
    linarith [Real.rpow_nonneg hX.le ε]
  · have := Real.rpow_le_rpow_of_exponent_ge hX h h1
    linarith [Real.rpow_nonneg hX.le (2 : ℝ)]

/-- **The Mellin step of Proposition 5.3.** If `Z(s) = Σ aₙ n^{-s}` on `Re s = 2`, and
`Z = E/(s - 1) + F` on `Re s > 0` with `E`, `F` holomorphic there and `Z ≪ 1 + |Im s|` on
`ε ≤ Re s ≤ 2`, `|Im s| ≥ 1`, then
`Σ aₙ w(n/X) = w̃(1) X E(1) + (1/2π) ∫ w̃(ε + iy) X^{ε+iy} Z(ε + iy) dy`. -/
theorem mellin_shift (w : YWeight) {X ε : ℝ} (hX : 0 < X) (hε : 0 < ε) (hε1 : ε < 1)
    {a : ℕ → ℂ} {Z E F : ℂ → ℂ}
    (hsum : ∀ y : ℝ, HasSum (fun n ↦ a n * (n : ℂ) ^ (-((2 : ℝ) + y * I))) (Z ((2 : ℝ) + y * I)))
    (hnorm : Summable fun n : ℕ ↦ ‖a n‖ * (n : ℝ) ^ (-2 : ℝ))
    (hZ : ∀ s : ℂ, 0 < s.re → s ≠ 1 → Z s = (s - 1)⁻¹ * E s + F s)
    (hE : DifferentiableOn ℂ E {s | 0 < s.re}) (hF : DifferentiableOn ℂ F {s | 0 < s.re})
    (hbound : ∃ K, ∀ s : ℂ, ε ≤ s.re → s.re ≤ 2 → 1 ≤ |s.im| → ‖Z s‖ ≤ K * (1 + |s.im|)) :
    HasSum (fun n ↦ a n * w.w (n / X))
      (mellinW w 1 * X * E 1 + 1 / (2 * Real.pi) *
        ∫ y : ℝ, mellinW w (ε + y * I) * (X : ℂ) ^ (ε + y * I) * Z (ε + y * I)) := by
  set U : Set ℂ := {s | 0 < s.re} with hUdef
  have hU : IsOpen U := isOpen_lt continuous_const continuous_re
  have hX0 : (X : ℂ) ≠ 0 := by exact_mod_cast hX.ne'
  have hXd : Differentiable ℂ fun s : ℂ ↦ (X : ℂ) ^ s :=
    fun s ↦ differentiableAt_id.const_cpow (Or.inl hX0)
  set f : ℂ → ℂ := fun s ↦ mellinW w s * (X : ℂ) ^ s * Z s with hfdef
  set h : ℂ → ℂ := fun s ↦ mellinW w s * (X : ℂ) ^ s * E s with hhdef
  set G : ℂ → ℂ := fun s ↦ mellinW w s * (X : ℂ) ^ s * F s + dslope h 1 s with hGdef
  set c : ℂ := h 1 with hcdef
  have hc : c = mellinW w 1 * X * E 1 := by simp [hcdef, hhdef]
  have hhU : DifferentiableOn ℂ h U :=
    (((differentiable_mellinW w).differentiableOn).mul hXd.differentiableOn).mul hE
  have hGU : DifferentiableOn ℂ G U :=
    ((((differentiable_mellinW w).differentiableOn).mul hXd.differentiableOn).mul hF).add
      ((differentiableOn_dslope (hU.mem_nhds (by simp [hUdef]))).2 hhU)
  set f' : ℂ → ℂ := fun s ↦ G s + c / (s - 1) with hf'def
  have hff' : ∀ s : ℂ, 0 < s.re → s ≠ 1 → f' s = f s := by
    intro s hs hs1
    have hs1' : s - 1 ≠ 0 := sub_ne_zero.2 hs1
    simp only [hf'def, hGdef, hfdef, dslope_of_ne _ hs1, slope_def_field, hZ s hs hs1, hcdef,
      hhdef]
    field_simp
    ring
  -- decay of `f` on the strip
  obtain ⟨KM, hKM⟩ := norm_mellinW_le w hε
  obtain ⟨KZ, hKZ⟩ := hbound
  set C := KM * (X ^ ε + X ^ (2 : ℝ)) * max KZ 0 with hCdef
  have hfbd : ∀ s : ℂ, ε ≤ s.re → s.re ≤ 2 → 1 ≤ |s.im| → ‖f s‖ * (1 + |s.im|) ^ 2 ≤ C := by
    intro s h1 h2 h3
    have hM := hKM s h1 h2
    have hZs : ‖Z s‖ ≤ max KZ 0 * (1 + |s.im|) :=
      (hKZ s h1 h2 h3).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
    have hXs : ‖(X : ℂ) ^ s‖ ≤ X ^ ε + X ^ (2 : ℝ) := by
      rw [norm_cpow_eq_rpow_re_of_pos hX]; exact rpow_le_add_rpow hX h1 h2
    have hKM0 : 0 ≤ KM := le_trans (by positivity) hM
    calc ‖f s‖ * (1 + |s.im|) ^ 2
        = ‖mellinW w s‖ * ‖(X : ℂ) ^ s‖ * ‖Z s‖ * (1 + |s.im|) ^ 2 := by
          simp only [hfdef, norm_mul]
      _ ≤ ‖mellinW w s‖ * (X ^ ε + X ^ (2 : ℝ)) * (max KZ 0 * (1 + |s.im|)) *
            (1 + |s.im|) ^ 2 := by gcongr
      _ = (‖mellinW w s‖ * (1 + |s.im|) ^ 3) * (X ^ ε + X ^ (2 : ℝ)) * max KZ 0 := by ring
      _ ≤ C := by rw [hCdef]; gcongr
  have hline : ∀ σ : ℝ, ε ≤ σ → σ ≤ 2 → σ ≠ 1 → Integrable fun y : ℝ ↦ f' (σ + y * I) := by
    intro σ h1 h2 h3
    have hpath : Continuous fun y : ℝ ↦ (σ : ℂ) + y * I := by fun_prop
    have hcont : Continuous fun y : ℝ ↦ f' (σ + y * I) := by
      refine (hGU.continuousOn.comp_continuous hpath fun y ↦ ?_).add
        (continuous_const.div (hpath.sub continuous_const) fun y hy ↦ ?_)
      · show 0 < ((σ : ℂ) + y * I).re
        simp; linarith
      · have := congrArg Complex.re hy; simp at this; exact h3 (by linarith)
    refine integrable_of_decay' hcont (K := C) (p := 2) le_rfl fun y hy ↦ ?_
    have hs : ((σ : ℂ) + y * I) ≠ 1 := fun h ↦ by
      have := congrArg Complex.im h; simp at this; rw [this] at hy; simp at hy; linarith
    rw [hff' _ (by simp; linarith) hs]
    simpa using hfbd (σ + y * I) (by simpa using h1) (by simpa using h2) (by simpa using hy)
  have hdec : ∀ δ > 0, ∃ T₀ : ℝ, ∀ T ≥ T₀, ∀ σ ∈ Icc ε 2,
      ‖f' (σ + T * I)‖ ≤ δ ∧ ‖f' (σ + ((-T : ℝ) : ℂ) * I)‖ ≤ δ := by
    intro δ hδ
    refine ⟨max 1 (C / δ), fun T hT σ hσ ↦ ?_⟩
    have hT1 : 1 ≤ T := le_trans (le_max_left _ _) hT
    have hTC : C / δ ≤ T := le_trans (le_max_right _ _) hT
    have key : ∀ τ : ℝ, |τ| = T → ‖f' (σ + τ * I)‖ ≤ δ := by
      intro τ hτ
      have hs : ((σ : ℂ) + τ * I) ≠ 1 := fun h ↦ by
        have := congrArg Complex.im h; simp at this; rw [this] at hτ; simp at hτ; linarith
      rw [hff' _ (by simp; linarith [hσ.1]) hs]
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
    exact ⟨key T (abs_of_nonneg (by linarith)), key (-T) (by rw [abs_neg]; exact abs_of_nonneg (by linarith))⟩
  have hshift := contour_shift (f := f') (G := G) (s₀ := 1) (c := c)
    (by simpa using hε1) (by norm_num) (hGU.mono fun s hs ↦ by
      rw [mem_reProdIm] at hs; show 0 < s.re; linarith [hs.1.1])
    (fun s hs ↦ rfl) (hline ε le_rfl (by linarith) hε1.ne) (hline 2 (by linarith) le_rfl (by norm_num))
    hdec
  have heq : ∀ σ : ℝ, 0 < σ → σ ≠ 1 →
      (∫ y : ℝ, f' (σ + y * I)) = ∫ y : ℝ, mellinW w (σ + y * I) * (X : ℂ) ^ (σ + y * I) *
        Z (σ + y * I) := by
    intro σ h0 h1
    refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
    refine hff' _ (by simpa using h0) fun h ↦ ?_
    have := congrArg Complex.re h; simp at this; exact h1 this
  rw [heq ε hε hε1.ne, heq 2 (by norm_num) (by norm_num)] at hshift
  have hL := hasSum_line w hX hsum hnorm
  convert hL using 1
  rw [← hc, eq_add_of_sub_eq hshift]
  generalize (∫ y : ℝ, mellinW w (ε + y * I) * (X : ℂ) ^ (ε + y * I) * Z (ε + y * I)) = J
  have hpi : (2 * Real.pi : ℂ) ≠ 0 := by exact_mod_cast (by positivity : (2 * Real.pi) ≠ 0)
  field_simp

/-- **Prop 5.3, analytic core**: the Mellin step for `Z_{c,d}` of Lemma 5.1. The main term is
`w̃(1) X P(1) ν_c(1) δ_d^{(c)}(1)`, with `P(1) = ζ(2)ζ(3)/ζ(6)` (`eProd_one`). -/
theorem mellin_shift_zCont (w : YWeight) {X ε : ℝ} (hX : 0 < X) (hε : 0 < ε) (hε1 : ε < 1)
    {c d : ℕ} (hc : c ≠ 0) (hd : d ≠ 0) :
    HasSum (fun n ↦ zCoef c d n * w.w (n / X))
      (mellinW w 1 * X * (eProd 1 * nuFac c 1 * deltaFac c d 1) + 1 / (2 * Real.pi) *
        ∫ y : ℝ, mellinW w (ε + y * I) * (X : ℂ) ^ (ε + y * I) * zCont c d (ε + y * I)) := by
  refine mellin_shift w hX hε hε1 (a := fun n ↦ zCoef c d n) (Z := zCont c d)
    (E := fun s ↦ eProd s * nuFac c s * deltaFac c d s)
    (F := fun s ↦ riemannZeta₀ s * (eProd s * nuFac c s * deltaFac c d s))
    (fun y ↦ zSeries_hasSum hc hd (by simp)) ?_ ?_ ?_ ?_ ?_
  · refine (summable_norm_zTerm (c := c) (d := d) (s := 2) (by norm_num)).congr fun n ↦ ?_
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp [zTerm]
    · rw [zTerm, norm_mul, norm_natCast_cpow_of_pos hn]
      simp
  · intro s _ hs1
    simp only [zCont, riemannZeta_eq_inv_sub_add hs1]
    ring
  · intro s hs
    exact ((differentiableOn_eProd s hs).mul (differentiableAt_nuFac c hs).differentiableWithinAt).mul
      (differentiableAt_deltaFac c d hs).differentiableWithinAt
  · intro s hs
    exact differentiable_riemannZeta₀.differentiableAt.differentiableWithinAt.mul
      (((differentiableOn_eProd s hs).mul
        (differentiableAt_nuFac c hs).differentiableWithinAt).mul
        (differentiableAt_deltaFac c d hs).differentiableWithinAt)
  · obtain ⟨K, hK, hKb⟩ := norm_zCont_le hε
    refine ⟨4 * K * (c : ℝ) ^ ε * (d : ℝ) ^ ε, fun s h1 h2 h3 ↦ ?_⟩
    have hs1 : s ≠ 1 := fun h ↦ by rw [h] at h3; simp at h3; linarith
    have hn1 : ‖s - 1‖⁻¹ ≤ 1 := by
      have : 1 ≤ ‖s - 1‖ := le_trans h3 (by simpa using abs_im_le_norm (s - 1))
      exact inv_le_one_of_one_le₀ this
    have hn2 : ‖s‖ ≤ 2 + |s.im| := by
      have := Complex.norm_le_abs_re_add_abs_im s
      rw [abs_of_pos (by linarith)] at this; linarith
    have hcd : 0 ≤ (c : ℝ) ^ ε * (d : ℝ) ^ ε := by positivity
    calc ‖zCont c d s‖ ≤ K * (‖s - 1‖⁻¹ + 1 + ‖s‖) * (c : ℝ) ^ ε * (d : ℝ) ^ ε :=
          hKb c d hc hd s h1 hs1
      _ = K * (‖s - 1‖⁻¹ + 1 + ‖s‖) * ((c : ℝ) ^ ε * (d : ℝ) ^ ε) := by ring
      _ ≤ K * (4 * (1 + |s.im|)) * ((c : ℝ) ^ ε * (d : ℝ) ^ ε) := by
          gcongr; linarith [abs_nonneg s.im]
      _ = 4 * K * (c : ℝ) ^ ε * (d : ℝ) ^ ε * (1 + |s.im|) := by ring

end Young.Hybrid
