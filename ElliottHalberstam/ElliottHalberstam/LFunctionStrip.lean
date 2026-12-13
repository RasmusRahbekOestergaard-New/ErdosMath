import ElliottHalberstam.DirichletSeriesBounds

/-!
# L-functions of periodic sequences of mean zero in the half plane `Re s > 0`

Let `Φ` be a function on `ZMod q` with `∑ Φ = 0` and `|Φ| ≤ 1`, and `S(n) = ∑_{1 ≤ m ≤ n} Φ(m)`.
By partial summation the L-function of `Φ` (Mathlib's `ZMod.LFunction`, defined through the
Hurwitz zeta function) is given for `Re s > 0` by the absolutely convergent series

`L(s, Φ) = ∑_{n ≥ 1} S(n) (n^{-s} − (n + 1)^{-s})`  (`LFunction_eq_stripSeries`).

Since `|S(n)| ≤ q` this gives `|L(s, Φ)| ≤ K q |s|` for `Re s ≥ 1/2`
(`exists_norm_LFunction_le_of_half_le_re`).
-/

open Finset Filter Topology

namespace ElliottHalberstam

variable {q : ℕ} [NeZero q]

/-- `S(n) = ∑_{1 ≤ m ≤ n} Φ(m)`. -/
noncomputable def periodicSum (Φ : ZMod q → ℂ) (n : ℕ) : ℂ :=
  ∑ m ∈ Ico 1 (n + 1), Φ (m : ZMod q)

/-- `n^{-s} − (n + 1)^{-s}`. -/
noncomputable def cpowDiff (n : ℕ) (s : ℂ) : ℂ := (n : ℂ) ^ (-s) - ((n + 1 : ℕ) : ℂ) ^ (-s)

/-- The series `∑_{n ≥ 1} S(n) (n^{-s} − (n + 1)^{-s})`. -/
noncomputable def stripSeries (Φ : ZMod q → ℂ) (s : ℂ) : ℂ :=
  ∑' n : ℕ, periodicSum Φ (n + 1) * cpowDiff (n + 1) s

theorem norm_periodicSum_le (Φ : ZMod q → ℂ) (h0 : ∑ i, Φ i = 0) (h1 : ∀ i, ‖Φ i‖ ≤ 1)
    (n : ℕ) : ‖periodicSum Φ n‖ ≤ q :=
  norm_sum_periodic_Ico_le Φ h0 h1 1 (n + 1)

theorem norm_cpowDiff_le {δ : ℝ} (hδ : 0 < δ) {s : ℂ} (hs : δ ≤ s.re) {n : ℕ} (hn : 1 ≤ n) :
    ‖cpowDiff n s‖ ≤ ‖s‖ * (n : ℝ) ^ (-(1 + δ)) := by
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith
  have hder : ∀ u ∈ Set.Icc (n : ℝ) (n + 1),
      HasDerivWithinAt (fun y : ℝ ↦ (y : ℂ) ^ (-s)) (-s * (u : ℂ) ^ (-s - 1))
        (Set.Icc (n : ℝ) (n + 1)) u := by
    intro u hu
    have hu0 : 0 < u := hn0.trans_le hu.1
    have h := ((hasDerivAt_id (u : ℂ)).cpow_const (c := -s)
      (Or.inl (by simpa using hu0))).comp_ofReal
    exact (by simpa using h :
      HasDerivAt (fun y : ℝ ↦ (y : ℂ) ^ (-s)) (-s * (u : ℂ) ^ (-s - 1)) u).hasDerivWithinAt
  have hbd : ∀ u ∈ Set.Icc (n : ℝ) (n + 1),
      ‖-s * (u : ℂ) ^ (-s - 1)‖ ≤ ‖s‖ * (n : ℝ) ^ (-(1 + δ)) := by
    intro u hu
    have hu1 : 1 ≤ u := hn1.trans hu.1
    have hu0 : 0 < u := by linarith
    rw [norm_mul, norm_neg, Complex.norm_cpow_eq_rpow_re_of_pos hu0]
    refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
    calc u ^ (-s - 1).re ≤ u ^ (-(1 + δ)) :=
          Real.rpow_le_rpow_of_exponent_le hu1 (by
            simp only [Complex.sub_re, Complex.neg_re, Complex.one_re]; linarith)
      _ ≤ (n : ℝ) ^ (-(1 + δ)) :=
          Real.antitoneOn_rpow_Ioi_of_exponent_nonpos (by linarith) hn0 hu0 hu.1
  have key := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (𝕜 := ℝ) hder hbd
    (convex_Icc _ _) (x := (n : ℝ)) (y := (n : ℝ) + 1) ⟨le_rfl, by linarith⟩
    ⟨by linarith, le_rfl⟩
  have h1 : ‖(n : ℝ) + 1 - (n : ℝ)‖ = 1 := by simp
  rw [h1, mul_one] at key
  have e1 : ((((n : ℝ) + 1 : ℝ)) : ℂ) = ((n + 1 : ℕ) : ℂ) := by push_cast; ring
  have e2 : (((n : ℝ)) : ℂ) = (n : ℂ) := Complex.ofReal_natCast n
  rw [e1, e2] at key
  rw [cpowDiff, norm_sub_rev]
  exact key

theorem norm_stripTerm_le (Φ : ZMod q → ℂ) (h0 : ∑ i, Φ i = 0) (h1 : ∀ i, ‖Φ i‖ ≤ 1)
    {δ : ℝ} (hδ : 0 < δ) {s : ℂ} (hs : δ ≤ s.re) (n : ℕ) :
    ‖periodicSum Φ (n + 1) * cpowDiff (n + 1) s‖
      ≤ q * ‖s‖ * ((n + 1 : ℕ) : ℝ) ^ (-(1 + δ)) := by
  rw [norm_mul, mul_assoc]
  exact mul_le_mul (norm_periodicSum_le Φ h0 h1 _) (norm_cpowDiff_le hδ hs (by omega))
    (norm_nonneg _) (Nat.cast_nonneg q)

theorem summable_succ_rpow {δ : ℝ} (hδ : 0 < δ) :
    Summable (fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ) ^ (-(1 + δ))) :=
  (summable_nat_add_iff 1).mpr (Real.summable_nat_rpow.mpr (by linarith))

theorem summable_stripTerm (Φ : ZMod q → ℂ) (h0 : ∑ i, Φ i = 0) (h1 : ∀ i, ‖Φ i‖ ≤ 1)
    {s : ℂ} (hs : 0 < s.re) :
    Summable (fun n : ℕ ↦ periodicSum Φ (n + 1) * cpowDiff (n + 1) s) :=
  Summable.of_norm_bounded ((summable_succ_rpow hs).mul_left (q * ‖s‖))
    (fun n ↦ norm_stripTerm_le Φ h0 h1 hs le_rfl n)

theorem norm_stripSeries_le (Φ : ZMod q → ℂ) (h0 : ∑ i, Φ i = 0) (h1 : ∀ i, ‖Φ i‖ ≤ 1)
    {δ : ℝ} (hδ : 0 < δ) {s : ℂ} (hs : δ ≤ s.re) :
    ‖stripSeries Φ s‖ ≤ q * ‖s‖ * ∑' n : ℕ, ((n + 1 : ℕ) : ℝ) ^ (-(1 + δ)) :=
  tsum_of_norm_bounded ((summable_succ_rpow hδ).hasSum.mul_left (q * ‖s‖))
    (fun n ↦ norm_stripTerm_le Φ h0 h1 hδ hs n)

theorem differentiableOn_stripSeries (Φ : ZMod q → ℂ) (h0 : ∑ i, Φ i = 0)
    (h1 : ∀ i, ‖Φ i‖ ≤ 1) : DifferentiableOn ℂ (stripSeries Φ) {s : ℂ | 0 < s.re} := by
  intro s hs
  have hs' : 0 < s.re := hs
  set U : Set ℂ := {w : ℂ | s.re / 2 < w.re} ∩ Metric.ball 0 (‖s‖ + 1) with hU
  have hUo : IsOpen U :=
    (isOpen_lt continuous_const Complex.continuous_re).inter Metric.isOpen_ball
  have hsU : s ∈ U := ⟨by show s.re / 2 < s.re; linarith, by simp⟩
  have hd : DifferentiableOn ℂ (stripSeries Φ) U := by
    refine Complex.differentiableOn_tsum_of_summable_norm
      (u := fun n : ℕ ↦ q * (‖s‖ + 1) * ((n + 1 : ℕ) : ℝ) ^ (-(1 + s.re / 2)))
      ((summable_succ_rpow (by linarith)).mul_left _) (fun n ↦ ?_) hUo (fun n w hw ↦ ?_)
    · have hn : ((n + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hn' : ((n + 1 + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      intro w _
      refine DifferentiableAt.differentiableWithinAt ?_
      unfold cpowDiff
      exact (((differentiableAt_id.neg).const_cpow (Or.inl hn)).sub
        ((differentiableAt_id.neg).const_cpow (Or.inl hn'))).const_mul _
    · refine (norm_stripTerm_le Φ h0 h1 (by linarith) hw.1.le n).trans ?_
      have hw2 : ‖w‖ ≤ ‖s‖ + 1 := by
        have := hw.2; rw [Metric.mem_ball, dist_zero_right] at this; exact this.le
      gcongr
  exact (hd.differentiableAt (hUo.mem_nhds hsU)).differentiableWithinAt

omit [NeZero q] in
/-- Partial summation for the partial sums of the Dirichlet series. -/
theorem sum_term_eq_strip (Φ : ZMod q → ℂ) (s : ℂ) (N : ℕ) :
    ∑ n ∈ range (N + 1), LSeries.term (fun n ↦ Φ (n : ZMod q)) s n
      = periodicSum Φ N * ((N + 1 : ℕ) : ℂ) ^ (-s)
        + ∑ k ∈ range N, periodicSum Φ (k + 1) * cpowDiff (k + 1) s := by
  rw [Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot (by omega), LSeries.term_zero, zero_add]
  have h1 : ∑ n ∈ Ico (0 + 1) (N + 1), LSeries.term (fun n ↦ Φ (n : ZMod q)) s n
      = ∑ n ∈ Ico 1 (N + 1), Φ (n : ZMod q) * (n : ℂ) ^ (-s) := by
    refine Finset.sum_congr rfl fun n hn ↦ ?_
    rw [LSeries.term_of_ne_zero (by have := (mem_Ico.mp hn).1; omega), Complex.cpow_neg,
      div_eq_mul_inv]
  rw [h1, sum_mul_eq_abel (fun n ↦ Φ (n : ZMod q)) (fun n : ℕ ↦ (n : ℂ) ^ (-s)) 1 (N + 1)
    (by omega), sub_eq_add_neg]
  congr 1
  rw [Finset.sum_Ico_eq_sum_range, Nat.add_sub_cancel, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [periodicSum, cpowDiff, add_comm 1 k]
  ring

theorem LSeries_eq_stripSeries (Φ : ZMod q → ℂ) (h0 : ∑ i, Φ i = 0) (h1 : ∀ i, ‖Φ i‖ ≤ 1)
    {s : ℂ} (hs : 1 < s.re) : LSeries (fun n ↦ Φ (n : ZMod q)) s = stripSeries Φ s := by
  have hs0 : 0 < s.re := by linarith
  have hL : Tendsto (fun N : ℕ ↦ ∑ n ∈ range (N + 1), LSeries.term (fun n ↦ Φ (n : ZMod q)) s n)
      atTop (𝓝 (LSeries (fun n ↦ Φ (n : ZMod q)) s)) :=
    ((ZMod.LSeriesSummable_of_one_lt_re Φ hs).hasSum.tendsto_sum_nat).comp
      (tendsto_add_atTop_nat 1)
  have hG : Tendsto (fun N : ℕ ↦ ∑ k ∈ range N, periodicSum Φ (k + 1) * cpowDiff (k + 1) s)
      atTop (𝓝 (stripSeries Φ s)) :=
    (summable_stripTerm Φ h0 h1 hs0).hasSum.tendsto_sum_nat
  have hT : Tendsto (fun N : ℕ ↦ periodicSum Φ N * ((N + 1 : ℕ) : ℂ) ^ (-s)) atTop (𝓝 0) := by
    have hr : Tendsto (fun N : ℕ ↦ (q : ℝ) * ((N + 1 : ℕ) : ℝ) ^ (-s.re)) atTop (𝓝 0) := by
      have h := (tendsto_rpow_neg_atTop hs0).comp
        ((tendsto_natCast_atTop_atTop (R := ℝ)).comp (tendsto_add_atTop_nat 1))
      simpa using h.const_mul (q : ℝ)
    refine squeeze_zero_norm (fun N ↦ ?_) hr
    rw [norm_mul, ← Complex.ofReal_natCast,
      Complex.norm_cpow_eq_rpow_re_of_pos (by positivity), Complex.neg_re]
    exact mul_le_mul_of_nonneg_right (norm_periodicSum_le Φ h0 h1 N) (by positivity)
  have hsum := hT.add hG
  rw [zero_add] at hsum
  refine tendsto_nhds_unique hL ?_
  convert hsum using 1
  funext N
  exact sum_term_eq_strip Φ s N

/-- **The L-function in `Re s > 0`.** -/
theorem LFunction_eq_stripSeries (Φ : ZMod q → ℂ) (h0 : ∑ i, Φ i = 0) (h1 : ∀ i, ‖Φ i‖ ≤ 1)
    {s : ℂ} (hs : 0 < s.re) : ZMod.LFunction Φ s = stripSeries Φ s := by
  have hU : IsOpen {s : ℂ | 0 < s.re} := isOpen_lt continuous_const Complex.continuous_re
  have hf : AnalyticOnNhd ℂ (ZMod.LFunction Φ) {s : ℂ | 0 < s.re} :=
    (ZMod.differentiable_LFunction_of_sum_zero h0).differentiableOn.analyticOnNhd hU
  have hg : AnalyticOnNhd ℂ (stripSeries Φ) {s : ℂ | 0 < s.re} :=
    (differentiableOn_stripSeries Φ h0 h1).analyticOnNhd hU
  have h2 : (2 : ℂ) ∈ {s : ℂ | 0 < s.re} := by simp
  have hev : ZMod.LFunction Φ =ᶠ[𝓝 (2 : ℂ)] stripSeries Φ := by
    have hopen : IsOpen {s : ℂ | 1 < s.re} := isOpen_lt continuous_const Complex.continuous_re
    filter_upwards [hopen.mem_nhds (show (2 : ℂ) ∈ {s : ℂ | 1 < s.re} by simp)] with z hz
    rw [ZMod.LFunction_eq_LSeries Φ hz, LSeries_eq_stripSeries Φ h0 h1 hz]
  exact hf.eqOn_of_preconnected_of_eventuallyEq hg
    (_root_.convex_halfSpace_re_gt 0).isPreconnected h2 hev hs

/-- **Polynomial bound in the half plane `Re s ≥ 1/2`.** -/
theorem exists_norm_LFunction_le_of_half_le_re :
    ∃ K > (0 : ℝ), ∀ (q : ℕ) [NeZero q] (Φ : ZMod q → ℂ), ∑ i, Φ i = 0 → (∀ i, ‖Φ i‖ ≤ 1) →
      ∀ s : ℂ, 1 / 2 ≤ s.re → ‖ZMod.LFunction Φ s‖ ≤ K * q * ‖s‖ := by
  have hK : 0 ≤ ∑' n : ℕ, ((n + 1 : ℕ) : ℝ) ^ (-(1 + 1 / 2 : ℝ)) :=
    tsum_nonneg fun n ↦ by positivity
  refine ⟨∑' n : ℕ, ((n + 1 : ℕ) : ℝ) ^ (-(1 + 1 / 2 : ℝ)) + 1, by linarith,
    fun q _ Φ h0 h1 s hs ↦ ?_⟩
  rw [LFunction_eq_stripSeries Φ h0 h1 (by linarith)]
  refine (norm_stripSeries_le Φ h0 h1 (by norm_num) hs).trans ?_
  have : 0 ≤ (q : ℝ) * ‖s‖ := by positivity
  nlinarith

/-- The same for a non-principal Dirichlet character. -/
theorem exists_norm_LFunction_char_le_of_half_le_re :
    ∃ K > (0 : ℝ), ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q), χ ≠ 1 →
      ∀ s : ℂ, 1 / 2 ≤ s.re → ‖DirichletCharacter.LFunction χ s‖ ≤ K * q * ‖s‖ := by
  obtain ⟨K, hK, h⟩ := exists_norm_LFunction_le_of_half_le_re
  exact ⟨K, hK, fun q _ χ hχ s hs ↦
    h q (fun i ↦ χ i) (MulChar.sum_eq_zero_of_ne_one hχ) (fun i ↦ χ.norm_le_one i) s hs⟩

end ElliottHalberstam
