import Mathlib

open Complex Metric Set Filter Topology
open scoped Real

theorem ComplexAnalysisExtra.great_picard_frequently {f : ℂ → ℂ} {c : ℂ} (hd : ∀ᶠ z in 𝓝[≠] c, DifferentiableAt ℂ f z)
    (hess : ¬ MeromorphicAt f c) {a b : ℂ} (hab : a ≠ b) :
    (∃ᶠ z in 𝓝[≠] c, f z = a) ∨ ∃ᶠ z in 𝓝[≠] c, f z = b := by sorry
