/-
Copyright 2026 Rasmus Rahbek Østergaard and contributors. Licensed under the Apache License 2.0.
-/
import Young.Hybrid.SideYoung

/-!
# From compactly supported coefficients to the dual bound (Theorem 1.5, stage E2)

`DualBound` asks for `Σ_x |Σ ∫_{dyadic T} β Λ|² ≤ D Σ ∫_{dyadic T} |β|²` for continuous `β`, while
the bilinear calculus works with continuous, compactly supported `β` (`SideSieve`).
`dualBound_of_sideSieve`: a side sieve on a neighbourhood of `dyadic T` gives the dual bound.
The proof multiplies `β` by continuous cutoffs `h_n → 1_{dyadic T}` and uses dominated convergence.
-/

open Finset MeasureTheory Filter Topology
open scoped ComplexConjugate

namespace Young.Hybrid

/-- A continuous cutoff, `1` on `dyadic T` and `0` outside its `1/(n+1)`-neighbourhood. -/
noncomputable def cutoff (T : ℝ) (n : ℕ) (t : ℝ) : ℝ :=
  max 0 (min 1 (min ((n + 1) * (|t| - T / 2) + 1) ((n + 1) * (T - |t|) + 1)))

theorem continuous_cutoff (T : ℝ) (n : ℕ) : Continuous (cutoff T n) := by
  unfold cutoff
  have ha : Continuous fun t : ℝ ↦ |t| := continuous_abs
  exact continuous_const.max (continuous_const.min
    (((continuous_const.mul (ha.sub continuous_const)).add continuous_const).min
      ((continuous_const.mul (continuous_const.sub ha)).add continuous_const)))

theorem cutoff_nonneg (T : ℝ) (n : ℕ) (t : ℝ) : 0 ≤ cutoff T n t := le_max_left _ _

theorem cutoff_le_one (T : ℝ) (n : ℕ) (t : ℝ) : cutoff T n t ≤ 1 :=
  max_le zero_le_one (min_le_left _ _)

theorem cutoff_eq_zero {T : ℝ} {n : ℕ} {t : ℝ}
    (ht : ¬ (T / 2 - 1 / (n + 1) ≤ |t| ∧ |t| ≤ T + 1 / (n + 1))) : cutoff T n t = 0 := by
  have hn : (0 : ℝ) < n + 1 := by positivity
  unfold cutoff
  refine max_eq_left ?_
  refine (min_le_right _ _).trans ?_
  rcases not_and_or.mp ht with h | h
  · refine (min_le_left _ _).trans ?_
    push_neg at h
    have := mul_lt_mul_of_pos_left (show 1 / ((n : ℝ) + 1) < T / 2 - |t| by linarith) hn
    rw [mul_one_div_cancel hn.ne'] at this
    linarith
  · refine (min_le_right _ _).trans ?_
    push_neg at h
    have := mul_lt_mul_of_pos_left (show 1 / ((n : ℝ) + 1) < |t| - T by linarith) hn
    rw [mul_one_div_cancel hn.ne'] at this
    linarith

theorem cutoff_eq_one {T : ℝ} {n : ℕ} {t : ℝ} (ht : t ∈ dyadic T) : cutoff T n t = 1 := by
  obtain ⟨h1, h2⟩ := ht
  have hn : (0 : ℝ) ≤ n + 1 := by positivity
  unfold cutoff
  have a : 1 ≤ (n + 1 : ℝ) * (|t| - T / 2) + 1 := by
    have := mul_nonneg hn (sub_nonneg.mpr h1); linarith
  have b : 1 ≤ (n + 1 : ℝ) * (T - |t|) + 1 := by
    have := mul_nonneg hn (sub_nonneg.mpr h2); linarith
  rw [min_eq_left (le_min a b), max_eq_right zero_le_one]

theorem measurableSet_dyadic (T : ℝ) : MeasurableSet (dyadic T) :=
  (isClosed_le continuous_const continuous_abs |>.inter
    (isClosed_le continuous_abs continuous_const)).measurableSet

theorem tendsto_cutoff (T : ℝ) (t : ℝ) :
    Tendsto (fun n ↦ cutoff T n t) atTop (𝓝 ((dyadic T).indicator 1 t)) := by
  by_cases ht : t ∈ dyadic T
  · rw [Set.indicator_of_mem ht]
    simp only [cutoff_eq_one ht, Pi.one_apply]
    exact tendsto_const_nhds
  · rw [Set.indicator_of_notMem ht]
    refine tendsto_const_nhds.congr' ?_
    simp only [dyadic, Set.mem_setOf_eq, not_and_or, not_le] at ht
    have hgap : 0 < max (T / 2 - |t|) (|t| - T) := by
      rcases ht with h | h
      · exact lt_max_of_lt_left (by linarith)
      · exact lt_max_of_lt_right (by linarith)
    obtain ⟨n₀, hn₀⟩ := exists_nat_one_div_lt hgap
    filter_upwards [eventually_ge_atTop n₀] with n hn
    symm
    refine cutoff_eq_zero ?_
    have : 1 / ((n : ℝ) + 1) ≤ 1 / ((n₀ : ℝ) + 1) :=
      one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.succ_le_succ hn)
    rintro ⟨h1, h2⟩
    have ha := abs_nonneg t
    rcases ht with h | h
    · rw [max_eq_left (by linarith)] at hn₀; linarith
    · rw [max_eq_right (by linarith)] at hn₀; linarith

/-- Dominated convergence along the cutoffs, for a continuous `f`. -/
theorem tendsto_integral_cutoff {T : ℝ} (hT : 0 ≤ T) {f : ℝ → ℂ} (hf : Continuous f) {m : ℕ}
    (hm : m ≠ 0) :
    Tendsto (fun n ↦ ∫ t, f t * (cutoff T n t : ℂ) ^ m) atTop (𝓝 (∫ t in dyadic T, f t)) := by
  rw [← integral_indicator (measurableSet_dyadic T)]
  set B : Set ℝ := Set.Icc (-(T + 1)) (T + 1)
  refine tendsto_integral_of_dominated_convergence (B.indicator fun t ↦ ‖f t‖)
    (fun n ↦ (hf.mul ((Complex.continuous_ofReal.comp (continuous_cutoff T n)).pow m)).aestronglyMeasurable)
    ((hf.norm.integrableOn_Icc).integrable_indicator measurableSet_Icc) (fun n ↦ ?_) ?_
  · refine Eventually.of_forall fun t ↦ ?_
    by_cases ht : t ∈ B
    · rw [Set.indicator_of_mem ht, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (cutoff_nonneg T n t)]
      exact mul_le_of_le_one_right (norm_nonneg _)
        (pow_le_one₀ (cutoff_nonneg T n t) (cutoff_le_one T n t))
    · rw [Set.indicator_of_notMem ht, cutoff_eq_zero, Complex.ofReal_zero, zero_pow hm, mul_zero,
        norm_zero]
      rintro ⟨_, h2⟩
      apply ht
      have : 1 / ((n : ℝ) + 1) ≤ 1 := by
        rw [div_le_one (by positivity)]; linarith [(n.cast_nonneg : (0 : ℝ) ≤ n)]
      exact abs_le.mp (h2.trans (by linarith))
  · refine Eventually.of_forall fun t ↦ ?_
    have h := (((Complex.continuous_ofReal.tendsto _).comp (tendsto_cutoff T t)).pow m).const_mul
      (f t)
    have e : (dyadic T).indicator f t = f t * (((dyadic T).indicator 1 t : ℝ) : ℂ) ^ m := by
      by_cases ht : t ∈ dyadic T
      · rw [Set.indicator_of_mem ht, Set.indicator_of_mem ht]; simp
      · rw [Set.indicator_of_notMem ht, Set.indicator_of_notMem ht]; simp [hm]
    rw [e]
    exact h

variable {k : ℕ}

/-- **The dual bound from a side sieve on a neighbourhood of `dyadic T`.** -/
theorem dualBound_of_sideSieve {Qs : Finset ℕ} {T N : ℝ} (hT : 0 ≤ T) {Λ : Kern k}
    (hΛ : ∀ q χ θ x, Continuous fun t ↦ Λ q χ θ t x) {S : Set ℝ} {δ : ℝ} (hδ : 0 < δ)
    (hS : ∀ t, T / 2 - δ ≤ |t| → |t| ≤ T + δ → t ∈ S) {D : ℝ}
    (h : SideSieve (famSet Qs k) S (fun x t p ↦ Λ x.1 x.2.1 x.2.2 t p) (pairs N) D) :
    DualBound Qs k T N Λ D := by
  intro β hβ
  set β' : (Σ q : ℕ, DirichletCharacter ℂ q × DirichletCharacter ℂ k) → ℝ → ℂ :=
    fun x t ↦ β x.1 x.2.1 x.2.2 t
  set Λ' : (Σ q : ℕ, DirichletCharacter ℂ q × DirichletCharacter ℂ k) → ℝ → ℕ × ℕ → ℂ :=
    fun x t p ↦ Λ x.1 x.2.1 x.2.2 t p
  set βn : ℕ → (Σ q : ℕ, DirichletCharacter ℂ q × DirichletCharacter ℂ k) → ℝ → ℂ :=
    fun n x t ↦ β' x t * (cutoff T n t : ℂ)
  -- the cutoff coefficients are admissible for large `n`
  obtain ⟨n₀, hn₀⟩ := exists_nat_one_div_lt hδ
  have hadm : ∀ n, n₀ ≤ n → BetaIn S (βn n) := by
    intro n hn
    refine ⟨fun x ↦ ⟨(hβ _ _ _).mul (Complex.continuous_ofReal.comp (continuous_cutoff T n)), ?_⟩,
      fun x t ht ↦ ?_⟩
    · refine HasCompactSupport.intro (isCompact_Icc (a := -(T + 1)) (b := T + 1)) fun t ht ↦ ?_
      simp only [βn]
      rw [cutoff_eq_zero, Complex.ofReal_zero, mul_zero]
      rintro ⟨_, h2⟩
      apply ht
      have : 1 / ((n : ℝ) + 1) ≤ 1 := by
        rw [div_le_one (by positivity)]; linarith [(n.cast_nonneg : (0 : ℝ) ≤ n)]
      exact abs_le.mp (h2.trans (by linarith))
    · simp only [βn]
      rw [cutoff_eq_zero, Complex.ofReal_zero, mul_zero]
      rintro ⟨h1, h2⟩
      have : 1 / ((n : ℝ) + 1) ≤ 1 / ((n₀ : ℝ) + 1) :=
        one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.succ_le_succ hn)
      exact ht (hS t (by linarith) (by linarith))
  -- limits
  have hlim1 : ∀ p, Tendsto (fun n ↦ sideSum (famSet Qs k) (βn n) Λ' p) atTop
      (𝓝 (dualVec Qs k T Λ β p)) := by
    intro p
    unfold sideSum dualVec
    rw [fam_eq_sum_famSet]
    refine tendsto_finsetSum _ fun x _ ↦ ?_
    have := tendsto_integral_cutoff hT ((hβ x.1 x.2.1 x.2.2).mul (hΛ x.1 x.2.1 x.2.2 p)) one_ne_zero
    refine this.congr fun n ↦ integral_congr_ae (Eventually.of_forall fun t ↦ ?_)
    simp only [βn, β', Λ', Pi.mul_apply]; ring
  have hlim2 : Tendsto (fun n ↦ bnrm (famSet Qs k) (βn n) ^ 2) atTop
      (𝓝 (betaNormSq Qs k T β)) := by
    simp only [bnrm_sq]
    unfold betaNormSq
    rw [fam_eq_sum_famSet]
    refine tendsto_finsetSum _ fun x _ ↦ ?_
    have hc : Continuous fun t ↦ ((‖β' x t‖ ^ 2 : ℝ) : ℂ) :=
      Complex.continuous_ofReal.comp ((hβ x.1 x.2.1 x.2.2).norm.pow 2)
    have h1 := tendsto_integral_cutoff hT hc two_ne_zero
    have e : ∀ n, (∫ t, ((‖β' x t‖ ^ 2 : ℝ) : ℂ) * (cutoff T n t : ℂ) ^ 2) =
        ((∫ t, ‖βn n x t‖ ^ 2 : ℝ) : ℂ) := by
      intro n
      rw [← integral_complex_ofReal]
      congr 1; funext t
      simp only [βn, norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (cutoff_nonneg _ _ _)]
      push_cast; ring
    simp only [e, integral_complex_ofReal] at h1
    have h2 := (Complex.continuous_re.tendsto _).comp h1
    simpa only [Function.comp_def, Complex.ofReal_re] using h2
  have hlimL : Tendsto (fun n ↦ ∑ p ∈ pairs N, ‖sideSum (famSet Qs k) (βn n) Λ' p‖ ^ 2) atTop
      (𝓝 (∑ p ∈ pairs N, ‖dualVec Qs k T Λ β p‖ ^ 2)) :=
    tendsto_finsetSum _ fun p _ ↦ ((hlim1 p).norm).pow 2
  exact le_of_tendsto_of_tendsto hlimL (hlim2.const_mul D)
    (eventually_atTop.2 ⟨n₀, fun n hn ↦ h _ (hadm n hn)⟩)

end Young.Hybrid
