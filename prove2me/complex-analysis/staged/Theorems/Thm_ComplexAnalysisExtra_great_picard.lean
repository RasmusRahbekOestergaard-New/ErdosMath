import Mathlib

open Complex Metric Set Filter Topology
open scoped Real

theorem ComplexAnalysisExtra.great_picard {f : ℂ → ℂ} {c a b : ℂ} (hab : a ≠ b)
    (hd : ∀ᶠ z in 𝓝[≠] c, DifferentiableAt ℂ f z) (ha : ∀ᶠ z in 𝓝[≠] c, f z ≠ a)
    (hb : ∀ᶠ z in 𝓝[≠] c, f z ≠ b) : MeromorphicAt f c := by sorry
