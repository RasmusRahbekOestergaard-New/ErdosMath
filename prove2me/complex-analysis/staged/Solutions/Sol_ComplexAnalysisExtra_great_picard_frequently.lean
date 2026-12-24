import Mathlib
import Theorems.Thm_ComplexAnalysisExtra_great_picard

open Complex Metric Set Filter Topology
open scoped Real
open ComplexAnalysisExtra

theorem solution {f : ℂ → ℂ} {c : ℂ} (hd : ∀ᶠ z in 𝓝[≠] c, DifferentiableAt ℂ f z)
    (hess : ¬ MeromorphicAt f c) {a b : ℂ} (hab : a ≠ b) :
    (∃ᶠ z in 𝓝[≠] c, f z = a) ∨ ∃ᶠ z in 𝓝[≠] c, f z = b := by
  by_contra h
  simp only [not_or, not_frequently] at h
  exact hess (great_picard hab hd h.1 h.2)
