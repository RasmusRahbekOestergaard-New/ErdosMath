import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Complex.TaylorSeries
import Mathlib.Analysis.Complex.OpenMapping
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Meromorphic.Basic
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.Complex.HasPrimitives
import Mathlib.Analysis.Meromorphic.Order
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Algebra.Polynomial.Reverse
import Theorems.Thm_ComplexAnalysisExtra_eq_of_re_mul_le

open Complex Filter Topology Metric Set Function
open scoped ComplexConjugate
open ComplexAnalysisExtra

theorem solution {f : ℂ → ℂ} (hf : Differentiable ℂ f) {a b : ℂ} (hb : b ≠ 0)
    (h : ∀ z, ∀ t : ℝ, 0 ≤ t → f z ≠ a + t * b) (z w : ℂ) : f z = f w := by
  set u := fun z => -(f z - a) / b with hu
  have hslit : ∀ z, u z ∈ slitPlane := by
    intro z
    rw [mem_slitPlane_iff]
    by_contra hc
    push Not at hc
    apply h z (-(u z).re) (by linarith [hc.1])
    have hu' : u z = ((u z).re : ℂ) := by apply Complex.ext <;> simp [hc.2]
    have : f z = a - u z * b := by simp only [hu]; field_simp; ring
    rw [this, hu']; simp only [ofReal_re, ofReal_neg]; ring
  set g := fun z => u z ^ ((2 : ℕ) : ℂ)⁻¹ with hg
  have hud : Differentiable ℂ u := fun z => (((hf z).sub_const a).neg).div_const b
  have hgd : Differentiable ℂ g := fun z =>
    DifferentiableAt.cpow (hud z) (differentiableAt_const _) (hslit z)
  have hre : ∀ z, ((-1 : ℂ) * g z).re ≤ 0 := by
    intro z
    have hne : u z ≠ 0 := slitPlane_ne_zero (hslit z)
    simp only [neg_one_mul, neg_re, Left.neg_nonpos_iff, hg]
    rw [cpow_def_of_ne_zero hne, exp_re]
    refine mul_nonneg (Real.exp_pos _).le (Real.cos_nonneg_of_mem_Icc ⟨?_, ?_⟩)
    · have := neg_pi_lt_arg (u z)
      simp only [log_im, mul_im, inv_re, inv_im, natCast_re, natCast_im]
      norm_num
      nlinarith [Real.pi_pos]
    · have := arg_le_pi (u z)
      simp only [log_im, mul_im, inv_re, inv_im, natCast_re, natCast_im]
      norm_num
      nlinarith [Real.pi_pos]
  have hgc := eq_of_re_mul_le hgd (neg_ne_zero.2 one_ne_zero) hre
  have hsq : ∀ z, g z ^ 2 = u z := fun z => cpow_nat_inv_pow _ two_ne_zero
  have huc : u z = u w := by rw [← hsq z, ← hsq w, hgc z w]
  simp only [hu, div_left_inj' hb, neg_inj, sub_left_inj] at huc
  exact huc
