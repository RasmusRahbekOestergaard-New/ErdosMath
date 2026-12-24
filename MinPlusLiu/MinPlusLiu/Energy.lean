/-
Section 6 (Lemma 6.1), "the summands are nonnegative because `E_λ = λ‖∑_g ε_g b_λ(· − S_g)‖₂²`":
the triangle-kernel energy `E_λ = ∑_{g,h} ε_g ε_h (1 − |S_g − S_h|/λ)₊` is nonnegative.

* `volume_inter_Icc`: the overlap of `[a, a+λ]` and `[b, b+λ]` has length `(λ − |a − b|)₊`.
* `energy_eq_integral`: `λ E_λ = ∫ (∑_g ε_g 1_{[S_g, S_g+λ]})²`.
* `energy_nonneg`: `E_λ ≥ 0` for all real weights `ε` and all `λ > 0`.
-/
import Mathlib

namespace MinPlusLiu

open Finset MeasureTheory

/-- The length of `[a, a+λ] ∩ [b, b+λ]` is `(λ − |a − b|)₊`. -/
theorem integral_indicator_inter_Icc (a b l : ℝ) :
    ∫ x, (Set.Icc a (a + l)).indicator (fun _ => (1 : ℝ)) x *
        (Set.Icc b (b + l)).indicator (fun _ => (1 : ℝ)) x = max (l - |a - b|) 0 := by
  have hprod : ∀ x, (Set.Icc a (a + l)).indicator (fun _ => (1 : ℝ)) x *
      (Set.Icc b (b + l)).indicator (fun _ => (1 : ℝ)) x
      = (Set.Icc (max a b) (min (a + l) (b + l))).indicator (fun _ => (1 : ℝ)) x := by
    intro x
    rw [← Set.Icc_inter_Icc]
    simp only [Set.indicator, Set.mem_inter_iff]
    split_ifs <;> simp_all
  simp_rw [hprod]
  rw [integral_indicator measurableSet_Icc, setIntegral_const, smul_eq_mul, mul_one,
    Measure.real, Real.volume_Icc, ENNReal.toReal_ofReal']
  congr 1
  rw [min_add_add_right, ← max_sub_min_eq_abs, max_comm b a, min_comm b a]
  ring

theorem integrable_indicator_mul (a b l : ℝ) :
    Integrable (fun x => (Set.Icc a (a + l)).indicator (fun _ => (1 : ℝ)) x *
        (Set.Icc b (b + l)).indicator (fun _ => (1 : ℝ)) x) := by
  have : (fun x => (Set.Icc a (a + l)).indicator (fun _ => (1 : ℝ)) x *
      (Set.Icc b (b + l)).indicator (fun _ => (1 : ℝ)) x)
      = (Set.Icc a (a + l)).indicator (fun x => (Set.Icc b (b + l)).indicator (fun _ => (1 : ℝ)) x) := by
    ext x; simp only [Set.indicator]; split_ifs <;> simp
  rw [this]
  apply Integrable.indicator _ measurableSet_Icc
  · exact (integrable_indicator_iff measurableSet_Icc).2 (integrableOn_const (by simp) (by simp))

/-- `∑_{g,h} ε_g ε_h (l − |S_g − S_h|)₊ = ∫ (∑_g ε_g 1_{[S_g, S_g + l]})²`. -/
theorem energy_eq_integral {ι : Type*} (G : Finset ι) (ε S : ι → ℝ) (l : ℝ) :
    ∑ g ∈ G, ∑ h ∈ G, ε g * ε h * max (l - |S g - S h|) 0
      = ∫ x, (∑ g ∈ G, ε g * (Set.Icc (S g) (S g + l)).indicator (fun _ => (1 : ℝ)) x) ^ 2 := by
  have hsq : ∀ x, (∑ g ∈ G, ε g * (Set.Icc (S g) (S g + l)).indicator (fun _ => (1 : ℝ)) x) ^ 2
      = ∑ g ∈ G, ∑ h ∈ G, ε g * ε h * ((Set.Icc (S g) (S g + l)).indicator (fun _ => (1 : ℝ)) x *
          (Set.Icc (S h) (S h + l)).indicator (fun _ => (1 : ℝ)) x) := by
    intro x
    rw [sq, Finset.sum_mul_sum]
    apply Finset.sum_congr rfl; intro g _
    apply Finset.sum_congr rfl; intro h _
    ring
  simp_rw [hsq]
  rw [integral_finsetSum]
  · apply Finset.sum_congr rfl; intro g _
    rw [integral_finsetSum]
    · apply Finset.sum_congr rfl; intro h _
      rw [integral_const_mul, integral_indicator_inter_Icc]
    · intro h _; exact (integrable_indicator_mul _ _ _).const_mul _
  · intro g _
    exact integrable_finsetSum _ (fun h _ => (integrable_indicator_mul _ _ _).const_mul _)

/-- Lemma 6.1: the energy `E_λ = ∑_{g,h} ε_g ε_h (1 − |S_g − S_h|/λ)₊` is nonnegative for every
choice of real weights and every scale `λ > 0`. -/
theorem energy_nonneg {ι : Type*} (G : Finset ι) (ε S : ι → ℝ) (l : ℝ) (hl : 0 < l) :
    0 ≤ ∑ g ∈ G, ∑ h ∈ G, ε g * ε h * max (1 - |S g - S h| / l) 0 := by
  have hscale : ∀ g h, max (1 - |S g - S h| / l) 0 = max (l - |S g - S h|) 0 / l := by
    intro g h
    rw [← max_div_div_right hl.le, zero_div, sub_div, div_self hl.ne']
  have : ∑ g ∈ G, ∑ h ∈ G, ε g * ε h * max (1 - |S g - S h| / l) 0
      = (∑ g ∈ G, ∑ h ∈ G, ε g * ε h * max (l - |S g - S h|) 0) / l := by
    rw [Finset.sum_div]
    apply Finset.sum_congr rfl; intro g _
    rw [Finset.sum_div]
    apply Finset.sum_congr rfl; intro h _
    rw [hscale]; ring
  rw [this, energy_eq_integral]
  exact div_nonneg (integral_nonneg (fun x => sq_nonneg _)) hl.le

end MinPlusLiu
