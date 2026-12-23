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

open Complex Filter Topology Metric Set Function
open scoped ComplexConjugate

theorem solution {f : ℂ → ℂ} (hf : Differentiable ℂ f) {a : ℂ} (ha : a ≠ 0) {b : ℝ}
    (hle : ∀ z, (a * f z).re ≤ b) (z w : ℂ) : f z = f w := by
  have he : Differentiable ℂ (fun z => cexp (a * f z)) := fun z => ((hf z).const_mul a).cexp
  have hb : Bornology.IsBounded (range fun z => cexp (a * f z)) := by
    rw [Metric.isBounded_iff_subset_closedBall 0]
    refine ⟨Real.exp b, ?_⟩
    rintro _ ⟨z, rfl⟩
    rw [mem_closedBall_zero_iff, norm_exp]
    exact Real.exp_le_exp.2 (hle z)
  have hc := he.apply_eq_apply_of_bounded hb
  have hderiv : ∀ x, deriv f x = 0 := by
    intro x
    have h1 : deriv (fun z => cexp (a * f z)) x = 0 := by
      have : (fun z => cexp (a * f z)) = fun _ => cexp (a * f x) := funext fun y => hc y x
      rw [this, deriv_const]
    have h2 := (((hf x).hasDerivAt.const_mul a).cexp).deriv
    rw [h1] at h2
    have := h2.symm
    rcases mul_eq_zero.1 this with h | h
    · exact absurd h (Complex.exp_ne_zero _)
    · rcases mul_eq_zero.1 h with h | h
      · exact absurd h ha
      · exact h
  exact is_const_of_deriv_eq_zero hf hderiv z w
