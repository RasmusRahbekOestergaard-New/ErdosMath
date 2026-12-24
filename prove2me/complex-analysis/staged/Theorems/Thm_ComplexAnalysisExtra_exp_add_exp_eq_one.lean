import Mathlib

open Complex Metric Set Filter Topology
open scoped Real

theorem ComplexAnalysisExtra.exp_add_exp_eq_one {f g : ℂ → ℂ} (hf : Differentiable ℂ f) (hg : Differentiable ℂ g)
    (h : ∀ z, cexp (f z) + cexp (g z) = 1) (z w : ℂ) : f z = f w ∧ g z = g w := by sorry
