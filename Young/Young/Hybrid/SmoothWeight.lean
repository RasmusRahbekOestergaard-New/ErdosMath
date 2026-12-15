/-
Copyright 2026 Rasmus Rahbek Østergaard and contributors. Licensed under the Apache License 2.0.
-/
import Young.Hybrid.Orthogonality

/-!
# The smoothed form of `Δ₂` (start of Young's Section 5.2)

Young majorizes `Δ₂` by the smooth sum

`S = ∫ w(|t|/T) ∑_q w(q/Q) ∑*_{ψ mod qk} (qk/φ(qk)) |∑ α_{a,b} ψ(a) \bar ψ(b) (a/b)^{it}|² dt`,

with `w` smooth, `w ≥ 1` on `[1/2, 1]` and `w = 0` outside `(1/4, 2)`. A weight exists
(`exists_yWeight`, from Mathlib's smooth bump functions), and `youngSum2 ≤ smoothSum`
(`youngSum2_le_smoothSum`), so bounds for `S` give bounds for `Δ₂`.

We put `|t|` in `w(|t|/T)` so that both signs of `t` are covered, matching the dyadic range
`T/2 ≤ |t| ≤ T` of our norms.
-/

open Finset MeasureTheory

namespace Young.Hybrid

/-- Young's weight `w`: smooth, nonnegative, `≥ 1` on `[1/2, 1]`, supported in `(1/4, 2)`. -/
structure YWeight where
  w : ℝ → ℝ
  smooth : ContDiff ℝ (⊤ : ℕ∞) w
  nonneg : ∀ x, 0 ≤ w x
  one_le : ∀ x, 1 / 2 ≤ x → x ≤ 1 → 1 ≤ w x
  supp : ∀ x, w x ≠ 0 → 1 / 4 < x ∧ x < 2

theorem exists_yWeight : Nonempty YWeight := by
  let f : ContDiffBump (3 / 4 : ℝ) := ⟨1 / 4, 1 / 2, by norm_num, by norm_num⟩
  refine ⟨⟨f, f.contDiff, fun x ↦ f.nonneg, fun x hx1 hx2 ↦ ?_, fun x hx ↦ ?_⟩⟩
  · rw [f.one_of_mem_closedBall]
    rw [Metric.mem_closedBall, Real.dist_eq, abs_le]
    show -(1 / 4 : ℝ) ≤ x - 3 / 4 ∧ x - 3 / 4 ≤ 1 / 4
    constructor <;> linarith
  · have : x ∈ Function.support f := hx
    rw [f.support_eq, Metric.mem_ball, Real.dist_eq, abs_lt] at this
    have h : -(1 / 2 : ℝ) < x - 3 / 4 ∧ x - 3 / 4 < 1 / 2 := this
    constructor <;> linarith [h.1, h.2]

theorem YWeight.continuous (w : YWeight) : Continuous w.w := w.smooth.continuous

/-- The moduli `1 ≤ q ≤ 2Q` (where `w(q/Q)` can be nonzero). -/
noncomputable def moduliW (Q : ℝ) : Finset ℕ := Icc 1 ⌊2 * Q⌋₊

open scoped Classical in
/-- The integrand of Young's smooth sum `S`. -/
noncomputable def smoothG (w : YWeight) (Q : ℝ) (k : ℕ) (T N : ℝ) (α : ℕ × ℕ → ℂ) (t : ℝ) :
    ℝ :=
  w.w (|t| / T) * ∑ q ∈ moduliW Q, w.w (q / Q) *
    ∑ ψ : DirichletCharacter ℂ (q * k) with ψ.IsPrimitive,
      ((q * k : ℕ) : ℝ) / ((q * k).totient : ℝ) * ‖∑ p ∈ pairs N, α p * lam1 ψ t p‖ ^ 2

/-- Young's smooth sum `S(Q, k, T, N; α)`. -/
noncomputable def smoothSum (w : YWeight) (Q : ℝ) (k : ℕ) (T N : ℝ) (α : ℕ × ℕ → ℂ) : ℝ :=
  ∫ t, smoothG w Q k T N α t

theorem continuous_smoothG (w : YWeight) (Q : ℝ) (k : ℕ) (T N : ℝ) (α : ℕ × ℕ → ℂ) :
    Continuous (smoothG w Q k T N α) := by
  unfold smoothG
  refine (w.continuous.comp (continuous_abs.div_const T)).mul
    (continuous_finsetSum _ fun q _ ↦ continuous_const.mul
      (continuous_finsetSum _ fun ψ _ ↦ continuous_const.mul ?_))
  exact (continuous_finsetSum _ fun p _ ↦ continuous_const.mul (continuous_lam1 ψ p)).norm.pow 2

theorem smoothG_nonneg (w : YWeight) (Q : ℝ) (k : ℕ) (T N : ℝ) (α : ℕ × ℕ → ℂ) (t : ℝ) :
    0 ≤ smoothG w Q k T N α t := by
  unfold smoothG
  have := w.nonneg (|t| / T)
  refine mul_nonneg this (sum_nonneg fun q _ ↦ mul_nonneg (w.nonneg _)
    (sum_nonneg fun ψ _ ↦ mul_nonneg (by positivity) (sq_nonneg _)))

theorem smoothG_eq_zero (w : YWeight) {Q T N : ℝ} {k : ℕ} (hT : 0 < T) (α : ℕ × ℕ → ℂ) {t : ℝ}
    (ht : 2 * T ≤ |t|) : smoothG w Q k T N α t = 0 := by
  unfold smoothG
  have : w.w (|t| / T) = 0 := by
    by_contra h
    have := (w.supp _ h).2
    rw [div_lt_iff₀ hT] at this
    linarith
  rw [this, zero_mul]

theorem integrable_smoothG (w : YWeight) {Q T N : ℝ} {k : ℕ} (hT : 0 < T) (α : ℕ × ℕ → ℂ) :
    Integrable (smoothG w Q k T N α) := by
  refine (continuous_smoothG w Q k T N α).integrable_of_hasCompactSupport ?_
  refine HasCompactSupport.intro (isCompact_Icc (a := -(2 * T)) (b := 2 * T)) fun t ht ↦ ?_
  apply smoothG_eq_zero w hT α
  rw [Set.mem_Icc, not_and_or, not_le, not_le] at ht
  rcases ht with h | h
  · rw [abs_of_neg (by linarith)]; linarith
  · rw [abs_of_pos (by linarith)]; linarith

theorem one_le_div_totient {n : ℕ} (hn : n ≠ 0) : (1 : ℝ) ≤ (n : ℝ) / (n.totient : ℝ) := by
  have h0 : 0 < n.totient := Nat.totient_pos.2 (Nat.pos_of_ne_zero hn)
  rw [le_div_iff₀ (by exact_mod_cast h0), one_mul]
  exact_mod_cast Nat.totient_le n

theorem moduliAll_subset_moduliW (Q : ℝ) : moduliAll Q ⊆ moduliW Q := by
  intro q hq
  unfold moduliAll at hq
  unfold moduliW
  rw [mem_filter, mem_Icc] at hq
  rw [mem_Icc]
  refine ⟨hq.1.1, hq.1.2.trans (Nat.floor_le_floor ?_)⟩
  have hQ1 : 1 ≤ Q := Nat.floor_pos.1 (by omega)
  linarith

open scoped Classical in
theorem famG2_le_smoothG (w : YWeight) {Q T N : ℝ} {k : ℕ} (hk : 1 ≤ k) (α : ℕ × ℕ → ℂ) {t : ℝ}
    (ht : t ∈ dyadic T) (hT : 0 < T) : famG2 Q k N α t ≤ smoothG w Q k T N α t := by
  unfold famG2 smoothG
  obtain ⟨ht1, ht2⟩ := ht
  have hw : 1 ≤ w.w (|t| / T) :=
    w.one_le _ (by rw [le_div_iff₀ hT]; linarith) (by rw [div_le_one hT]; exact ht2)
  have hS : 0 ≤ ∑ q ∈ moduliW Q, w.w (q / Q) *
      ∑ ψ : DirichletCharacter ℂ (q * k) with ψ.IsPrimitive,
        ((q * k : ℕ) : ℝ) / ((q * k).totient : ℝ) * ‖∑ p ∈ pairs N, α p * lam1 ψ t p‖ ^ 2 :=
    sum_nonneg fun q _ ↦ mul_nonneg (w.nonneg _)
      (sum_nonneg fun ψ _ ↦ mul_nonneg (by positivity) (sq_nonneg _))
  refine le_trans ?_ (le_mul_of_one_le_left hS hw)
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (moduliAll_subset_moduliW Q)
    fun q _ _ ↦ mul_nonneg (w.nonneg _)
      (sum_nonneg fun ψ _ ↦ mul_nonneg (by positivity) (sq_nonneg _)))
  refine sum_le_sum fun q hq ↦ ?_
  unfold moduliAll at hq
  rw [mem_filter, mem_Icc] at hq
  have hq0 : (0 : ℝ) < q := by exact_mod_cast hq.1.1
  have hQ : 0 < Q := by
    by_contra h
    push Not at h
    have := Nat.floor_eq_zero.2 (show Q < 1 by linarith)
    have := hq.1.2
    omega
  have hQq : (q : ℝ) ≤ Q := (Nat.cast_le.2 hq.1.2).trans (Nat.floor_le hQ.le)
  have hwq : 1 ≤ w.w (q / Q) :=
    w.one_le _ (by rw [le_div_iff₀ hQ]; linarith [hq.2]) (by rw [div_le_one hQ]; exact hQq)
  have hqk : q * k ≠ 0 := Nat.mul_ne_zero (by omega) (by omega)
  have hS' : 0 ≤ ∑ ψ : DirichletCharacter ℂ (q * k) with ψ.IsPrimitive,
      ((q * k : ℕ) : ℝ) / ((q * k).totient : ℝ) * ‖∑ p ∈ pairs N, α p * lam1 ψ t p‖ ^ 2 :=
    sum_nonneg fun ψ _ ↦ mul_nonneg (by positivity) (sq_nonneg _)
  refine le_trans ?_ (le_mul_of_one_le_left hS' hwq)
  exact sum_le_sum fun ψ _ ↦ le_mul_of_one_le_left (sq_nonneg _) (one_le_div_totient hqk)

/-- **`Δ₂ ≤ S`**: the sharp form is bounded by Young's smooth sum. -/
theorem youngSum2_le_smoothSum (w : YWeight) {Q T N : ℝ} {k : ℕ} (hk : 1 ≤ k) (hT : 0 < T)
    (α : ℕ × ℕ → ℂ) : youngSum2 Q k T N α ≤ smoothSum w Q k T N α := by
  unfold youngSum2 smoothSum
  have hmeas : MeasurableSet (dyadic T) :=
    (measurableSet_le measurable_const continuous_abs.measurable).inter
      (measurableSet_le continuous_abs.measurable measurable_const)
  calc ∫ t in dyadic T, famG2 Q k N α t ≤ ∫ t in dyadic T, smoothG w Q k T N α t :=
        setIntegral_mono_on (integrableOn_dyadic (continuous_famG2 _ _ _ _) T)
          (integrable_smoothG w hT α).integrableOn hmeas
          fun t ht ↦ famG2_le_smoothG w hk α ht hT
    _ ≤ ∫ t, smoothG w Q k T N α t :=
        setIntegral_le_integral (integrable_smoothG w hT α)
          (Filter.Eventually.of_forall fun t ↦ smoothG_nonneg w Q k T N α t)

/-- A bound for the smooth sum bounds `Δ₂`. -/
theorem youngBound2_of_smooth (w : YWeight) {Q T N D : ℝ} {k : ℕ} (hk : 1 ≤ k) (hT : 0 < T)
    (h : ∀ α : ℕ × ℕ → ℂ, smoothSum w Q k T N α ≤ D * ∑ p ∈ pairs N, ‖α p‖ ^ 2) :
    YoungBound2 Q k T N D :=
  fun α ↦ (youngSum2_le_smoothSum w hk hT α).trans (h α)

end Young.Hybrid
