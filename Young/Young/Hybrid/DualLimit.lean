/-
Copyright 2026 Rasmus Rahbek Østergaard and contributors. Licensed under the Apache License 2.0.
-/
import Young.Hybrid.SideYoung

/-!
# From compactly supported coefficients to the dual bound (Theorem 1.5, stage E2)

`DualBound` asks for `Σ_x |Σ ∫_{dyadic T} β Λ|² ≤ D Σ ∫_{dyadic T} |β|²` for continuous `β`, while
the bilinear calculus works with continuous, compactly supported `β` (`SideSieve`).
`dualBound_of_sideSieve`: a side sieve on `dyadic T` gives the dual bound.
The proof multiplies `β` by continuous cutoffs `h_n`, supported in `dyadic T`, with
`h_n → 1_{dyadic T}` away from the four boundary points, and uses dominated convergence.
-/

open Finset MeasureTheory Filter Topology
open scoped ComplexConjugate

namespace Young.Hybrid

/-- A continuous cutoff, `0` outside `dyadic T` and `1` on `T/2 + 1/(n+1) ≤ |t| ≤ T - 1/(n+1)`. -/
noncomputable def cutoff (T : ℝ) (n : ℕ) (t : ℝ) : ℝ :=
  max 0 (min 1 (min ((n + 1) * (|t| - T / 2)) ((n + 1) * (T - |t|))))

theorem continuous_cutoff (T : ℝ) (n : ℕ) : Continuous (cutoff T n) := by
  unfold cutoff
  have ha : Continuous fun t : ℝ ↦ |t| := continuous_abs
  exact continuous_const.max (continuous_const.min
    ((continuous_const.mul (ha.sub continuous_const)).min
      (continuous_const.mul (continuous_const.sub ha))))

theorem cutoff_nonneg (T : ℝ) (n : ℕ) (t : ℝ) : 0 ≤ cutoff T n t := le_max_left _ _

theorem cutoff_le_one (T : ℝ) (n : ℕ) (t : ℝ) : cutoff T n t ≤ 1 :=
  max_le zero_le_one (min_le_left _ _)

theorem cutoff_eq_zero {T : ℝ} (n : ℕ) {t : ℝ} (ht : t ∉ dyadic T) : cutoff T n t = 0 := by
  have hn : (0 : ℝ) < n + 1 := by positivity
  unfold cutoff
  refine max_eq_left ((min_le_right _ _).trans ?_)
  simp only [dyadic, Set.mem_setOf_eq, not_and_or, not_le] at ht
  rcases ht with h | h
  · exact (min_le_left _ _).trans (mul_nonpos_of_nonneg_of_nonpos hn.le (by linarith))
  · exact (min_le_right _ _).trans (mul_nonpos_of_nonneg_of_nonpos hn.le (by linarith))

theorem measurableSet_dyadic (T : ℝ) : MeasurableSet (dyadic T) :=
  (isClosed_le continuous_const continuous_abs |>.inter
    (isClosed_le continuous_abs continuous_const)).measurableSet

theorem tendsto_cutoff (T : ℝ) {t : ℝ} (h1 : |t| ≠ T / 2) (h2 : |t| ≠ T) :
    Tendsto (fun n ↦ cutoff T n t) atTop (𝓝 ((dyadic T).indicator 1 t)) := by
  by_cases ht : t ∈ dyadic T
  · rw [Set.indicator_of_mem ht, Pi.one_apply]
    obtain ⟨a, b⟩ := ht
    have ha : 0 < |t| - T / 2 := sub_pos.2 (lt_of_le_of_ne a (Ne.symm h1))
    have hb : 0 < T - |t| := sub_pos.2 (lt_of_le_of_ne b h2)
    obtain ⟨n₀, hn₀⟩ := exists_nat_one_div_lt (lt_min ha hb)
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop n₀] with n hn
    have hn' : (0 : ℝ) < n + 1 := by positivity
    have hle : 1 / ((n : ℝ) + 1) ≤ 1 / ((n₀ : ℝ) + 1) :=
      one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.succ_le_succ hn)
    have key : ∀ x : ℝ, 1 / ((n₀ : ℝ) + 1) < x → 1 ≤ (n + 1) * x := by
      intro x hx
      have := mul_le_mul_of_nonneg_left (show 1 / ((n : ℝ) + 1) ≤ x by linarith) hn'.le
      rwa [mul_one_div_cancel hn'.ne'] at this
    unfold cutoff
    rw [min_eq_left (le_min (key _ (hn₀.trans_le (min_le_left _ _)))
      (key _ (hn₀.trans_le (min_le_right _ _)))), max_eq_right zero_le_one]
  · rw [Set.indicator_of_notMem ht]
    simp only [cutoff_eq_zero _ ht]
    exact tendsto_const_nhds

theorem ae_ne_boundary (T : ℝ) : ∀ᵐ t ∂(volume : Measure ℝ), |t| ≠ T / 2 ∧ |t| ≠ T := by
  have hc : ({T / 2, -(T / 2), T, -T} : Set ℝ).Countable := by
    simp only [Set.countable_insert, Set.countable_singleton]
  filter_upwards [measure_eq_zero_iff_ae_notMem.1 (hc.measure_zero volume)] with t ht
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at ht
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · rcases abs_eq_abs.1 (h.trans (abs_of_nonneg (by
      by_contra hT; push_neg at hT; have := abs_nonneg t; linarith)).symm) with h' | h'
    · exact ht.1 h'
    · exact ht.2.1 h'
  · rcases abs_eq_abs.1 (h.trans (abs_of_nonneg (by
      by_contra hT; push_neg at hT; have := abs_nonneg t; linarith)).symm) with h' | h'
    · exact ht.2.2.1 h'
    · exact ht.2.2.2 h'

/-- Dominated convergence along the cutoffs, for a continuous `f`. -/
theorem tendsto_integral_cutoff (T : ℝ) {f : ℝ → ℂ} (hf : Continuous f) {m : ℕ} (hm : m ≠ 0) :
    Tendsto (fun n ↦ ∫ t, f t * (cutoff T n t : ℂ) ^ m) atTop (𝓝 (∫ t in dyadic T, f t)) := by
  rw [← integral_indicator (measurableSet_dyadic T)]
  set B : Set ℝ := Set.Icc (-|T|) |T|
  have hsub : dyadic T ⊆ B := fun t ht ↦ abs_le.1 (ht.2.trans (le_abs_self T))
  refine tendsto_integral_of_dominated_convergence (B.indicator fun t ↦ ‖f t‖)
    (fun n ↦ (hf.mul ((Complex.continuous_ofReal.comp (continuous_cutoff T n)).pow m)).aestronglyMeasurable)
    ((hf.norm.integrableOn_Icc).integrable_indicator measurableSet_Icc) (fun n ↦ ?_) ?_
  · refine Eventually.of_forall fun t ↦ ?_
    by_cases ht : t ∈ dyadic T
    · rw [Set.indicator_of_mem (hsub ht), norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (cutoff_nonneg T n t)]
      exact mul_le_of_le_one_right (norm_nonneg _)
        (pow_le_one₀ (cutoff_nonneg T n t) (cutoff_le_one T n t))
    · rw [cutoff_eq_zero n ht, Complex.ofReal_zero, zero_pow hm, mul_zero, norm_zero]
      exact Set.indicator_nonneg (fun _ _ ↦ norm_nonneg _) t
  · filter_upwards [ae_ne_boundary T] with t ht
    have h := (((Complex.continuous_ofReal.tendsto _).comp (tendsto_cutoff T ht.1 ht.2)).pow
      m).const_mul (f t)
    have e : (dyadic T).indicator f t = f t * (((dyadic T).indicator 1 t : ℝ) : ℂ) ^ m := by
      by_cases ht : t ∈ dyadic T
      · rw [Set.indicator_of_mem ht, Set.indicator_of_mem ht]; simp
      · rw [Set.indicator_of_notMem ht, Set.indicator_of_notMem ht]; simp [hm]
    rw [e]
    exact h

variable {k : ℕ}

/-- **The dual bound from a side sieve on `dyadic T`.** -/
theorem dualBound_of_sideSieve {Qs : Finset ℕ} {T N : ℝ} {Λ : Kern k}
    (hΛ : ∀ q χ θ x, Continuous fun t ↦ Λ q χ θ t x) {D : ℝ}
    (h : SideSieve (famSet Qs k) (dyadic T) (fun x t p ↦ Λ x.1 x.2.1 x.2.2 t p) (pairs N) D) :
    DualBound Qs k T N Λ D := by
  intro β hβ
  set β' : (Σ q : ℕ, DirichletCharacter ℂ q × DirichletCharacter ℂ k) → ℝ → ℂ :=
    fun x t ↦ β x.1 x.2.1 x.2.2 t
  set Λ' : (Σ q : ℕ, DirichletCharacter ℂ q × DirichletCharacter ℂ k) → ℝ → ℕ × ℕ → ℂ :=
    fun x t p ↦ Λ x.1 x.2.1 x.2.2 t p
  set βn : ℕ → (Σ q : ℕ, DirichletCharacter ℂ q × DirichletCharacter ℂ k) → ℝ → ℂ :=
    fun n x t ↦ β' x t * (cutoff T n t : ℂ)
  have hadm : ∀ n, BetaIn (dyadic T) (βn n) := by
    intro n
    refine ⟨fun x ↦ ⟨(hβ _ _ _).mul (Complex.continuous_ofReal.comp (continuous_cutoff T n)), ?_⟩,
      fun x t ht ↦ ?_⟩
    · refine HasCompactSupport.intro (isCompact_Icc (a := -|T|) (b := |T|)) fun t ht ↦ ?_
      simp only [βn]
      rw [cutoff_eq_zero n fun h' ↦ ht (abs_le.1 (h'.2.trans (le_abs_self T))),
        Complex.ofReal_zero, mul_zero]
    · simp only [βn]
      rw [cutoff_eq_zero n ht, Complex.ofReal_zero, mul_zero]
  have hlim1 : ∀ p, Tendsto (fun n ↦ sideSum (famSet Qs k) (βn n) Λ' p) atTop
      (𝓝 (dualVec Qs k T Λ β p)) := by
    intro p
    unfold sideSum dualVec
    rw [fam_eq_sum_famSet]
    refine tendsto_finsetSum _ fun x _ ↦ ?_
    have := tendsto_integral_cutoff T ((hβ x.1 x.2.1 x.2.2).mul (hΛ x.1 x.2.1 x.2.2 p)) one_ne_zero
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
    have h1 := tendsto_integral_cutoff T hc two_ne_zero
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
  exact le_of_tendsto_of_tendsto' hlimL (hlim2.const_mul D) fun n ↦ h _ (hadm n)

end Young.Hybrid
