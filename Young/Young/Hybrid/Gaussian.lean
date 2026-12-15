/-
Copyright 2026 Rasmus Rahbek Østergaard and contributors. Licensed under the Apache License 2.0.
-/
import Mathlib

/-!
# A Gaussian form of Gallagher's lemma

For a finite sum `S(t) = ∑_n d_n e^{i t λ_n}` and `T > 0`,

`∫ e^{−π t²/T²} |S(t)|² dt = (T²/π) ∫ |∑_n d_n e^{−a (x − λ_n)²}|² dx`,  `a = T²/(2π)`

(`kernel_identity`). Both sides equal `T ∑_{m,n} d_m \bar d_n e^{−T²(λ_m − λ_n)²/(4π)}`. This turns
the mean square of `S` over `|t| ≤ T` into a mean square, over `x`, of sums whose coefficients
are concentrated on `|λ_n − x| ≲ 1/T`. It replaces Gallagher's lemma (which needs Plancherel
for step functions) in the proof of the hybrid large sieve.
-/

open Complex MeasureTheory Finset

namespace Young.Hybrid

/-- `∫ e^{−π t²/T²} e^{i u t} dt = T e^{−T² u²/(4π)}`. -/
theorem integral_kernel_exp {T : ℝ} (hT : 0 < T) (u : ℝ) :
    ∫ t : ℝ, cexp (-((Real.pi / T ^ 2 : ℝ) : ℂ) * t ^ 2 + (u * I) * t + 0) =
      T * cexp (-((T ^ 2 * u ^ 2 / (4 * Real.pi) : ℝ) : ℂ)) := by
  have hb : (-((Real.pi / T ^ 2 : ℝ) : ℂ)).re < 0 := by
    simp only [neg_re, ofReal_re, Left.neg_neg_iff]; positivity
  rw [integral_cexp_quadratic hb (u * I) 0]
  have h1 : ((Real.pi : ℂ) / -(-((Real.pi / T ^ 2 : ℝ) : ℂ))) = ((T ^ 2 : ℝ) : ℂ) := by
    have : (Real.pi : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
    have hT' : (T : ℂ) ≠ 0 := ofReal_ne_zero.2 hT.ne'
    push_cast; field_simp
  have h2 : ((T ^ 2 : ℝ) : ℂ) ^ (1 / 2 : ℂ) = T := by
    rw [show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by push_cast; ring, ← ofReal_cpow (by positivity)]
    congr 1
    rw [← Real.sqrt_eq_rpow, Real.sqrt_sq hT.le]
  rw [h1, h2]
  congr 2
  have : (Real.pi : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
  have hT' : (T : ℂ) ≠ 0 := ofReal_ne_zero.2 hT.ne'
  push_cast
  field_simp
  ring_nf
  rw [I_sq]
  ring

/-- `∫ e^{−a(x−u)²} e^{−a(x−v)²} dx = √(π/(2a)) e^{−a(u−v)²/2}`. -/
theorem integral_gauss_mul {a : ℝ} (ha : 0 < a) (u v : ℝ) :
    ∫ x : ℝ, ((Real.exp (-a * (x - u) ^ 2) * Real.exp (-a * (x - v) ^ 2) : ℝ) : ℂ) =
      (Real.sqrt (Real.pi / (2 * a)) : ℂ) * cexp (-((a * (u - v) ^ 2 / 2 : ℝ) : ℂ)) := by
  have hb : (-(2 * a : ℂ)).re < 0 := by simp; positivity
  have h : ∀ x : ℝ, ((Real.exp (-a * (x - u) ^ 2) * Real.exp (-a * (x - v) ^ 2) : ℝ) : ℂ) =
      cexp (-(2 * a : ℂ) * x ^ 2 + (2 * a * (u + v) : ℂ) * x + (-(a * (u ^ 2 + v ^ 2)) : ℂ)) := by
    intro x
    rw [← Real.exp_add, ofReal_exp]
    congr 1
    push_cast; ring
  simp_rw [h]
  rw [integral_cexp_quadratic hb]
  have h1 : ((Real.pi : ℂ) / -(-(2 * a : ℂ))) = ((Real.pi / (2 * a) : ℝ) : ℂ) := by
    push_cast; ring
  have h2 : ((Real.pi / (2 * a) : ℝ) : ℂ) ^ (1 / 2 : ℂ) = (Real.sqrt (Real.pi / (2 * a)) : ℂ) := by
    rw [show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by push_cast; ring, ← ofReal_cpow (by positivity),
      Real.sqrt_eq_rpow]
  rw [h1, h2]
  congr 2
  have ha' : (a : ℂ) ≠ 0 := ofReal_ne_zero.2 ha.ne'
  push_cast
  field_simp
  ring

/-! ### The identity -/

section identity

variable (s : Finset ℕ) (d : ℕ → ℂ) (lam : ℕ → ℝ)

/-- `S(t) = ∑_n d_n e^{i t λ_n}`. -/
noncomputable def expSum (t : ℝ) : ℂ := ∑ n ∈ s, d n * cexp ((t * lam n : ℝ) * I)

/-- `G(x) = ∑_n d_n e^{−a (x − λ_n)²}`. -/
noncomputable def gaussSum' (a x : ℝ) : ℂ :=
  ∑ n ∈ s, d n * ((Real.exp (-a * (x - lam n) ^ 2) : ℝ) : ℂ)

theorem normSq_cast_eq (z : ℂ) : ((‖z‖ ^ 2 : ℝ) : ℂ) = z * (starRingEnd ℂ) z := by
  rw [mul_conj, normSq_eq_norm_sq]

/-- The `t`-side, expanded. -/
theorem integral_kernel_expSum {T : ℝ} (hT : 0 < T) :
    ((∫ t : ℝ, Real.exp (-(Real.pi / T ^ 2) * t ^ 2) * ‖expSum s d lam t‖ ^ 2 : ℝ) : ℂ) =
      ∑ m ∈ s, ∑ n ∈ s, d m * (starRingEnd ℂ) (d n) *
        (T * cexp (-((T ^ 2 * (lam m - lam n) ^ 2 / (4 * Real.pi) : ℝ) : ℂ))) := by
  have hb : (-((Real.pi / T ^ 2 : ℝ) : ℂ)).re < 0 := by
    simp only [neg_re, ofReal_re, Left.neg_neg_iff]; positivity
  have h : ∀ t : ℝ, ((Real.exp (-(Real.pi / T ^ 2) * t ^ 2) * ‖expSum s d lam t‖ ^ 2 : ℝ) : ℂ) =
      ∑ m ∈ s, ∑ n ∈ s, d m * (starRingEnd ℂ) (d n) *
        cexp (-((Real.pi / T ^ 2 : ℝ) : ℂ) * t ^ 2 + ((lam m - lam n : ℝ) * I) * t + 0) := by
    intro t
    rw [ofReal_mul, normSq_cast_eq, expSum, map_sum, sum_mul_sum, mul_sum]
    refine sum_congr rfl fun m _ ↦ ?_
    rw [mul_sum]
    refine sum_congr rfl fun n _ ↦ ?_
    rw [map_mul, ← exp_conj, ofReal_exp]
    have e : cexp (-((Real.pi / T ^ 2 : ℝ) : ℂ) * t ^ 2 + ((lam m - lam n : ℝ) * I) * t + 0) =
        cexp ((-(Real.pi / T ^ 2) * t ^ 2 : ℝ)) * (cexp ((t * lam m : ℝ) * I) *
          cexp ((starRingEnd ℂ) ((t * lam n : ℝ) * I))) := by
      rw [← exp_add, ← exp_add]
      congr 1
      simp only [map_mul, conj_ofReal, conj_I]
      push_cast; ring
    rw [e]; ring
  simp_rw [← integral_complex_ofReal, h]
  rw [integral_finsetSum _ fun m _ ↦ integrable_finsetSum _ fun n _ ↦
    (integrable_cexp_quadratic' hb _ _).const_mul _]
  refine sum_congr rfl fun m _ ↦ ?_
  rw [integral_finsetSum _ fun n _ ↦ (integrable_cexp_quadratic' hb _ _).const_mul _]
  refine sum_congr rfl fun n _ ↦ ?_
  rw [integral_const_mul, integral_kernel_exp hT]

/-- The `x`-side, expanded. -/
theorem integral_gaussSum' {a : ℝ} (ha : 0 < a) :
    ((∫ x : ℝ, ‖gaussSum' s d lam a x‖ ^ 2 : ℝ) : ℂ) =
      ∑ m ∈ s, ∑ n ∈ s, d m * (starRingEnd ℂ) (d n) *
        ((Real.sqrt (Real.pi / (2 * a)) : ℂ) * cexp (-((a * (lam m - lam n) ^ 2 / 2 : ℝ) : ℂ))) := by
  have hb : (-(2 * a : ℂ)).re < 0 := by simp; positivity
  have hint : ∀ u v : ℝ, Integrable (fun x : ℝ ↦
      ((Real.exp (-a * (x - u) ^ 2) * Real.exp (-a * (x - v) ^ 2) : ℝ) : ℂ)) := by
    intro u v
    have h : (fun x : ℝ ↦ ((Real.exp (-a * (x - u) ^ 2) * Real.exp (-a * (x - v) ^ 2) : ℝ) : ℂ)) =
        fun x : ℝ ↦ cexp (-(2 * a : ℂ) * x ^ 2 + (2 * a * (u + v) : ℂ) * x +
          (-(a * (u ^ 2 + v ^ 2)) : ℂ)) := by
      funext x
      rw [← Real.exp_add, ofReal_exp]
      congr 1
      push_cast; ring
    rw [h]; exact integrable_cexp_quadratic' hb _ _
  have h : ∀ x : ℝ, ((‖gaussSum' s d lam a x‖ ^ 2 : ℝ) : ℂ) =
      ∑ m ∈ s, ∑ n ∈ s, d m * (starRingEnd ℂ) (d n) *
        ((Real.exp (-a * (x - lam m) ^ 2) * Real.exp (-a * (x - lam n) ^ 2) : ℝ) : ℂ) := by
    intro x
    rw [normSq_cast_eq, gaussSum', map_sum, sum_mul_sum]
    refine sum_congr rfl fun m _ ↦ ?_
    refine sum_congr rfl fun n _ ↦ ?_
    rw [map_mul, conj_ofReal]; push_cast; ring
  simp_rw [← integral_complex_ofReal, h]
  rw [integral_finsetSum _ fun m _ ↦ integrable_finsetSum _ fun n _ ↦
    (hint _ _).const_mul _]
  refine sum_congr rfl fun m _ ↦ ?_
  rw [integral_finsetSum _ fun n _ ↦ (hint _ _).const_mul _]
  refine sum_congr rfl fun n _ ↦ ?_
  rw [integral_const_mul, integral_gauss_mul ha]

/-- **The Gaussian form of Gallagher's lemma.** With `a = T²/(2π)`,
`∫ e^{−π t²/T²} |S(t)|² dt = (T²/π) ∫ |∑_n d_n e^{−a (x − λ_n)²}|² dx`. -/
theorem kernel_identity {T : ℝ} (hT : 0 < T) :
    ∫ t : ℝ, Real.exp (-(Real.pi / T ^ 2) * t ^ 2) * ‖expSum s d lam t‖ ^ 2 =
      T ^ 2 / Real.pi * ∫ x : ℝ, ‖gaussSum' s d lam (T ^ 2 / (2 * Real.pi)) x‖ ^ 2 := by
  have ha : 0 < T ^ 2 / (2 * Real.pi) := by positivity
  apply ofReal_injective
  rw [integral_kernel_expSum s d lam hT, ofReal_mul, integral_gaussSum' s d lam ha, mul_sum]
  refine sum_congr rfl fun m _ ↦ ?_
  rw [mul_sum]
  refine sum_congr rfl fun n _ ↦ ?_
  have hs : Real.sqrt (Real.pi / (2 * (T ^ 2 / (2 * Real.pi)))) = Real.pi / T := by
    rw [show Real.pi / (2 * (T ^ 2 / (2 * Real.pi))) = (Real.pi / T) ^ 2 by
      field_simp]
    exact Real.sqrt_sq (by positivity)
  rw [hs]
  have he : T ^ 2 / (2 * Real.pi) * (lam m - lam n) ^ 2 / 2 =
      T ^ 2 * (lam m - lam n) ^ 2 / (4 * Real.pi) := by field_simp; ring
  rw [he]
  have : (Real.pi : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
  have hT' : (T : ℂ) ≠ 0 := ofReal_ne_zero.2 hT.ne'
  push_cast
  field_simp

theorem integrable_kernel_expSum {T : ℝ} (hT : 0 < T) :
    Integrable (fun t : ℝ ↦ Real.exp (-(Real.pi / T ^ 2) * t ^ 2) * ‖expSum s d lam t‖ ^ 2) := by
  by_contra H
  have hb : (-((Real.pi / T ^ 2 : ℝ) : ℂ)).re < 0 := by
    simp only [neg_re, ofReal_re, Left.neg_neg_iff]; positivity
  -- the complex version is integrable, being a finite sum of integrable functions
  have hc : Integrable (fun t : ℝ ↦
      ((Real.exp (-(Real.pi / T ^ 2) * t ^ 2) * ‖expSum s d lam t‖ ^ 2 : ℝ) : ℂ)) := by
    have h : (fun t : ℝ ↦
        ((Real.exp (-(Real.pi / T ^ 2) * t ^ 2) * ‖expSum s d lam t‖ ^ 2 : ℝ) : ℂ)) =
        fun t : ℝ ↦ ∑ m ∈ s, ∑ n ∈ s, d m * (starRingEnd ℂ) (d n) *
          cexp (-((Real.pi / T ^ 2 : ℝ) : ℂ) * t ^ 2 + ((lam m - lam n : ℝ) * I) * t + 0) := by
      funext t
      rw [ofReal_mul, normSq_cast_eq, expSum, map_sum, sum_mul_sum, mul_sum]
      refine sum_congr rfl fun m _ ↦ ?_
      rw [mul_sum]
      refine sum_congr rfl fun n _ ↦ ?_
      rw [map_mul, ← exp_conj, ofReal_exp]
      have e : cexp (-((Real.pi / T ^ 2 : ℝ) : ℂ) * t ^ 2 + ((lam m - lam n : ℝ) * I) * t + 0) =
          cexp ((-(Real.pi / T ^ 2) * t ^ 2 : ℝ)) * (cexp ((t * lam m : ℝ) * I) *
            cexp ((starRingEnd ℂ) ((t * lam n : ℝ) * I))) := by
        rw [← exp_add, ← exp_add]
        congr 1
        simp only [map_mul, conj_ofReal, conj_I]
        push_cast; ring
      rw [e]; ring
    rw [h]
    exact integrable_finsetSum _ fun m _ ↦ integrable_finsetSum _ fun n _ ↦
      (integrable_cexp_quadratic' hb _ _).const_mul _
  refine H ((hc.norm).congr (Filter.Eventually.of_forall fun t ↦ ?_))
  simp only [Complex.norm_real, Real.norm_eq_abs]
  exact abs_of_nonneg (by positivity)

theorem integrable_normSq_gaussSum' {a : ℝ} (ha : 0 < a) :
    Integrable (fun x : ℝ ↦ ‖gaussSum' s d lam a x‖ ^ 2) := by
  have hb : (-(2 * a : ℂ)).re < 0 := by simp; positivity
  have hint : ∀ u v : ℝ, Integrable (fun x : ℝ ↦
      ((Real.exp (-a * (x - u) ^ 2) * Real.exp (-a * (x - v) ^ 2) : ℝ) : ℂ)) := by
    intro u v
    have h : (fun x : ℝ ↦ ((Real.exp (-a * (x - u) ^ 2) * Real.exp (-a * (x - v) ^ 2) : ℝ) : ℂ)) =
        fun x : ℝ ↦ cexp (-(2 * a : ℂ) * x ^ 2 + (2 * a * (u + v) : ℂ) * x +
          (-(a * (u ^ 2 + v ^ 2)) : ℂ)) := by
      funext x
      rw [← Real.exp_add, ofReal_exp]
      congr 1
      push_cast; ring
    rw [h]; exact integrable_cexp_quadratic' hb _ _
  have hc : Integrable (fun x : ℝ ↦ ((‖gaussSum' s d lam a x‖ ^ 2 : ℝ) : ℂ)) := by
    have h : (fun x : ℝ ↦ ((‖gaussSum' s d lam a x‖ ^ 2 : ℝ) : ℂ)) =
        fun x : ℝ ↦ ∑ m ∈ s, ∑ n ∈ s, d m * (starRingEnd ℂ) (d n) *
          ((Real.exp (-a * (x - lam m) ^ 2) * Real.exp (-a * (x - lam n) ^ 2) : ℝ) : ℂ) := by
      funext x
      rw [normSq_cast_eq, gaussSum', map_sum, sum_mul_sum]
      refine sum_congr rfl fun m _ ↦ ?_
      refine sum_congr rfl fun n _ ↦ ?_
      rw [map_mul, conj_ofReal]; push_cast; ring
    rw [h]
    exact integrable_finsetSum _ fun m _ ↦ integrable_finsetSum _ fun n _ ↦
      (hint _ _).const_mul _
  refine (hc.norm).congr (Filter.Eventually.of_forall fun x ↦ ?_)
  simp only [Complex.norm_real, Real.norm_eq_abs]
  exact abs_of_nonneg (by positivity)

end identity

end Young.Hybrid
