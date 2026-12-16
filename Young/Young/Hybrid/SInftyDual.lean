/-
Copyright 2026 Rasmus Rahbek Østergaard and contributors. Licensed under the Apache License 2.0.
-/
import Young.Hybrid.SInftyDetect

/-!
# The dual weight (blueprint, Prop. 5.5, Step 7)

In `O₊` the modulus sum enters as `(D/kr) w(D/(krQ))`, a function of `1/r`. To reuse the Mellin
machinery of Prop. 5.3 (`mellin_shift`), which handles `∑ a_n w(n/X)`, we pass to the dual weight
`w^♯(t) = w(1/(2t)) / t²`. It is again an admissible weight (`YWeight`), and
`w(a/n) · a/n² = w^♯(n/(2a)) / (4a)` (`w_div_mul_eq_dual`).
-/

open Finset

namespace Young.Hybrid

/-- The function `t ↦ w(1/(2t)) / t²`. -/
noncomputable def dualFun (w : YWeight) (t : ℝ) : ℝ := w.w (1 / (2 * t)) / t ^ 2

theorem dualFun_eq_zero (w : YWeight) {t : ℝ} (ht : t < 1 / 4) : dualFun w t = 0 := by
  unfold dualFun
  rw [div_eq_zero_iff]
  left
  by_contra h
  obtain ⟨h1, h2⟩ := w.supp _ h
  rcases le_or_gt t 0 with h0 | h0
  · have : 1 / (2 * t) ≤ 0 := by
      rcases h0.lt_or_eq with h0 | h0
      · exact (div_neg_of_pos_of_neg one_pos (by linarith)).le
      · simp [h0]
    linarith
  · rw [div_lt_iff₀ (by linarith)] at h2
    linarith

theorem contDiff_dualFun (w : YWeight) : ContDiff ℝ (⊤ : ℕ∞) (dualFun w) := by
  rw [contDiff_iff_contDiffAt]
  intro t
  rcases lt_or_ge t (1 / 4) with ht | ht
  · refine contDiffAt_const (c := (0 : ℝ)).congr_of_eventuallyEq ?_
    filter_upwards [Iio_mem_nhds ht] with u hu
    exact dualFun_eq_zero w hu
  · have ht0 : t ≠ 0 := by intro h; rw [h] at ht; norm_num at ht
    unfold dualFun
    refine ContDiffAt.div ?_ (contDiffAt_id.pow 2) (pow_ne_zero 2 ht0)
    refine (w.smooth.contDiffAt).comp t ?_
    exact contDiffAt_const.div (contDiffAt_const.mul contDiffAt_id) (by simpa using ht0)

/-- **The dual weight** `w^♯(t) = w(1/(2t)) / t²`. -/
noncomputable def wDual (w : YWeight) : YWeight where
  w := dualFun w
  smooth := contDiff_dualFun w
  nonneg := fun t ↦ div_nonneg (w.nonneg _) (sq_nonneg t)
  one_le := fun t h1 h2 ↦ by
    unfold dualFun
    have ht : 0 < t := by linarith
    have hw : 1 ≤ w.w (1 / (2 * t)) := by
      refine w.one_le _ ?_ ?_
      · rw [le_div_iff₀ (by positivity)]; nlinarith
      · rw [div_le_iff₀ (by positivity)]; linarith
    rw [le_div_iff₀ (by positivity)]
    nlinarith
  supp := fun t h ↦ by
    have h' : w.w (1 / (2 * t)) ≠ 0 := by
      intro h0; apply h; unfold dualFun; rw [h0, zero_div]
    by_cases ht : t < 1 / 4
    · exact absurd (dualFun_eq_zero w ht) h
    push Not at ht
    have ht0 : 0 < t := by linarith
    obtain ⟨_, h2⟩ := w.supp _ h'
    refine ⟨?_, ?_⟩
    · rcases ht.lt_or_eq with h3 | h3
      · exact h3
      · exfalso; rw [← h3] at h2; norm_num at h2
    · by_contra h3
      push Not at h3
      have : 1 / (2 * t) ≤ 1 / 4 := by
        rw [div_le_iff₀ (by positivity)]; linarith
      exact (w.supp _ h').1.not_ge this

theorem wDual_w (w : YWeight) (t : ℝ) : (wDual w).w t = w.w (1 / (2 * t)) / t ^ 2 := rfl

/-- **The dual weight identity**: `w(a/n) · a/n² = w^♯(n/(2a)) / (4a)` for `a, n > 0`. -/
theorem w_div_mul_eq_dual (w : YWeight) {a n : ℝ} (ha : 0 < a) (hn : 0 < n) :
    w.w (a / n) * (a / n ^ 2) = (wDual w).w (n / (2 * a)) / (4 * a) := by
  rw [wDual_w]
  have e : 1 / (2 * (n / (2 * a))) = a / n := by field_simp
  rw [e]
  field_simp
  ring

end Young.Hybrid
