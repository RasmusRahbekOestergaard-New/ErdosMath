import Mathlib

open Complex Metric Set Filter Topology
open scoped Real

theorem ComplexAnalysisExtra.little_picard {f : ℂ → ℂ} (hf : Differentiable ℂ f) {a b : ℂ} (hab : a ≠ b)
    (ha : ∀ z, f z ≠ a) (hb : ∀ z, f z ≠ b) (z w : ℂ) : f z = f w := by sorry
