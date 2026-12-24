import Mathlib
import Theorems.Thm_ComplexAnalysisExtra_little_picard

open Complex Metric Set Filter Topology
open scoped Real
open ComplexAnalysisExtra

theorem solution {f g : ℂ → ℂ} (hf : Differentiable ℂ f) (hg : Differentiable ℂ g)
    (h : ∀ z, cexp (f z) + cexp (g z) = 1) (z w : ℂ) : f z = f w ∧ g z = g w := by
  have const_of {k : ℂ → ℂ} (hk : Differentiable ℂ k) (hk1 : ∀ z, cexp (k z) ≠ 1) :
      ∀ z w, k z = k w := by
    have hE : Differentiable ℂ (fun z => cexp (k z)) := fun z => (hk z).cexp
    have hEc := little_picard hE zero_ne_one (fun z => exp_ne_zero _) hk1
    refine is_const_of_deriv_eq_zero hk fun x => ?_
    have h1 : deriv (fun z => cexp (k z)) x = cexp (k x) * deriv k x :=
      ((hk x).hasDerivAt.cexp).deriv
    have h2 : (fun z => cexp (k z)) = fun _ => cexp (k 0) := funext fun z => hEc z 0
    rw [h2, deriv_const] at h1
    exact (mul_eq_zero.1 h1.symm).resolve_left (exp_ne_zero _)
  have hf1 : ∀ z, cexp (f z) ≠ 1 := fun z h1 => exp_ne_zero (g z) (by linear_combination h z - h1)
  have hg1 : ∀ z, cexp (g z) ≠ 1 := fun z h1 => exp_ne_zero (f z) (by linear_combination h z - h1)
  exact ⟨const_of hf hf1 z w, const_of hg hg1 z w⟩
