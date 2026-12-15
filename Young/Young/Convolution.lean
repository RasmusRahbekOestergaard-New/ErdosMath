/-
Copyright 2026 Rasmus Rahbek Østergaard and contributors. Licensed under the Apache License 2.0.

Young's convolution inequality, in the forms used in this repository.

The proof is the Carleson project's (`Young/Carleson/`, copied verbatim apart from the module
prefix; Apache 2.0, © the Carleson project authors). This file restates it for scalar-valued
functions and proves the discrete case on a countable discrete group with counting measure
(for instance `ℤ` or `ZMod q`), where convolution is the sum `∑ y, f y * g (x - y)`.
-/
import Young.Carleson.MeasureTheory.Integral.MeanInequalities

open MeasureTheory ENNReal
open scoped Convolution

namespace Young

variable {𝕜 : Type*} [RCLike 𝕜]
  {G : Type*} [MeasurableSpace G] [AddGroup G] [TopologicalSpace G] [IsTopologicalAddGroup G]
  [BorelSpace G] [LocallyCompactSpace G] [SecondCountableTopology G]
  {μ : Measure G} [μ.IsAddHaarMeasure] [μ.IsAddRightInvariant]

/-- **Young's convolution inequality** for scalar-valued functions on a locally compact,
second countable group with a (right-invariant) Haar measure: if `1 ≤ p, q, r` and
`1/p + 1/q = 1/r + 1`, then `‖f ⋆ g‖_r ≤ ‖f‖_p ‖g‖_q`. -/
theorem eLpNorm_convolution_le {p q r : ℝ≥0∞} (hp : 1 ≤ p) (hq : 1 ≤ q) (hr : 1 ≤ r)
    (hpqr : p⁻¹ + q⁻¹ = r⁻¹ + 1) (f g : G → 𝕜) :
    eLpNorm (f ⋆[ContinuousLinearMap.mul 𝕜 𝕜, μ] g) r μ ≤ eLpNorm f p μ * eLpNorm g q μ := by
  have h := ENNReal.eLpNorm_convolution_le_of_norm_le_mul (ContinuousLinearMap.mul 𝕜 𝕜)
    (μ := μ) hp hq hr hpqr (f := f) (g := g) 1 (fun x y => by simp)
  simpa using h

/-- Counting measure on a countable discrete group is an additive Haar measure. -/
instance isAddHaarMeasure_count {H : Type*} [MeasurableSpace H] [AddGroup H] [TopologicalSpace H]
    [DiscreteTopology H] [BorelSpace H] :
    (Measure.count : Measure H).IsAddHaarMeasure where
  __ := (inferInstance : (Measure.count : Measure H).IsAddLeftInvariant)
  lt_top_of_isCompact K hK := by
    rw [Measure.count_apply_finite' hK.finite_of_discrete (hK.finite_of_discrete.measurableSet)]
    exact ENNReal.natCast_lt_top _
  open_pos U _ hU := by
    obtain ⟨x, hx⟩ := hU
    exact (Measure.count_ne_zero_iff.mpr ⟨x, hx⟩)

/-- **Young's convolution inequality, discrete form**: on a countable discrete additive group
with counting measure (for instance `ℤ`, `ℤⁿ` or `ZMod q`), with `1 ≤ p, q, r` and
`1/p + 1/q = 1/r + 1`, the `ℓ^r` norm of `x ↦ ∑ y, f y * g (x - y)` is at most
`‖f‖_{ℓ^p} ‖g‖_{ℓ^q}`. -/
theorem eLpNorm_convolution_count_le {H : Type*} [MeasurableSpace H] [AddGroup H]
    [TopologicalSpace H] [DiscreteTopology H] [Countable H] [MeasurableSingletonClass H]
    [BorelSpace H] {p q r : ℝ≥0∞} (hp : 1 ≤ p) (hq : 1 ≤ q) (hr : 1 ≤ r)
    (hpqr : p⁻¹ + q⁻¹ = r⁻¹ + 1) (f g : H → 𝕜) :
    eLpNorm (f ⋆[ContinuousLinearMap.mul 𝕜 𝕜, Measure.count] g) r Measure.count ≤
      eLpNorm f p Measure.count * eLpNorm g q Measure.count :=
  eLpNorm_convolution_le hp hq hr hpqr f g

/-- The discrete convolution is the expected sum, whenever it converges. -/
theorem convolution_count_apply {H : Type*} [MeasurableSpace H] [AddGroup H]
    [Countable H] [MeasurableSingletonClass H] (f g : H → 𝕜) (x : H) :
    (f ⋆[ContinuousLinearMap.mul 𝕜 𝕜, Measure.count] g) x =
      ∫ y, f y * g (x - y) ∂Measure.count := rfl

end Young
