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

open Complex Filter Topology Metric Set Function
open scoped ComplexConjugate

theorem solution (p : Polynomial ℂ) :
    ∃ z : ℂ, ‖z‖ = 1 ∧ ‖p.leadingCoeff‖ ≤ ‖p.eval z‖ := by
  set q := p.reverse
  obtain ⟨z, hz, hmax⟩ := Complex.exists_mem_frontier_isMaxOn_norm (U := ball (0 : ℂ) 1)
    isBounded_ball ⟨0, mem_ball_self one_pos⟩ (q.differentiable.diffContOnCl)
  rw [frontier_ball _ one_ne_zero, mem_sphere_zero_iff_norm] at hz
  have hz0 : z ≠ 0 := by rintro rfl; simp at hz
  have hle := hmax (subset_closure (mem_ball_self one_pos))
  simp only [mem_ofPred_eq, comp_apply] at hle
  rw [← Polynomial.coeff_zero_eq_eval_zero, Polynomial.coeff_zero_reverse] at hle
  refine ⟨z⁻¹, by rw [norm_inv, hz, inv_one], hle.trans (le_of_eq ?_)⟩
  let _ : Invertible z⁻¹ := invertibleOfNonzero (inv_ne_zero hz0)
  have := Polynomial.eval₂_reverse_mul_pow (RingHom.id ℂ) z⁻¹ p
  rw [invOf_eq_inv, inv_inv] at this
  simp only [Polynomial.eval₂_id] at this
  rw [← this, norm_mul, norm_pow, norm_inv, hz, inv_one, one_pow, mul_one]
