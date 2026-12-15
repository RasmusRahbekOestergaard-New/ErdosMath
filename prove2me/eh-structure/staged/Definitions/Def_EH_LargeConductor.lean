import Mathlib
import Definitions.Def_EH_SiegelTheorem
import Definitions.Def_EH_PrimitiveCancellation

open Finset
open scoped Classical

namespace ElliottHalberstam

/-- Part of the primitive wave with conductor strictly greater than D. -/
noncomputable def largeConductorWave (x : ℝ) (D : ℕ) {q : ℕ} [NeZero q]
    (a : (ZMod q)ˣ) : ℂ :=
  ∑ χ ∈ univ.erase (1 : DirichletCharacter ℂ q) with D < χ.conductor,
    (starRingEnd ℂ) (χ a) * psiChar x χ.primitiveCharacter

/-- The dropped terms, with the boundary conductor D included. -/
noncomputable def smallConductorWave (x : ℝ) (D : ℕ) {q : ℕ} [NeZero q]
    (a : (ZMod q)ˣ) : ℂ :=
  ∑ χ ∈ univ.erase (1 : DirichletCharacter ℂ q) with χ.conductor ≤ D,
    (starRingEnd ℂ) (χ a) * psiChar x χ.primitiveCharacter

/-- Maximum over all reduced residues, retaining the complex sum inside the norm. -/
noncomputable def ELarge (x : ℝ) (D q : ℕ) : ℝ :=
  if h : q = 0 then 0 else
    letI : NeZero q := ⟨h⟩
    ⨆ a : (ZMod q)ˣ, ‖largeConductorWave x D a‖ / (q.totient : ℝ)

/-- Absolute majorant for the discarded part after grouping by conductor. -/
noncomputable def smallConductorMass (x : ℝ) (D q : ℕ) : ℝ :=
  (q.totient : ℝ)⁻¹ * ∑ d ∈ q.divisors with 2 ≤ d,
    if d ≤ D then primSum ⌊x⌋₊ d else 0

/-- A single log-saving target with the small conductors removed. -/
def LargeConductorBound (θ A B : ℝ) : Prop :=
  ∃ C > (0 : ℝ), ∀ x : ℝ, 2 < x →
    ∑ q ∈ Icc 1 ⌊x ^ θ⌋₊, ELarge x ⌊Real.log x ^ B⌋₊ q ≤ C * x / Real.log x ^ A

/-- Restrict the large-conductor estimate to the moduli x^σ < q ≤ x^θ. -/
def LargeConductorTail (σ θ A B : ℝ) : Prop :=
  ∃ C > (0 : ℝ), ∀ x : ℝ, 2 < x →
    ∑ q ∈ Ioc ⌊x ^ σ⌋₊ ⌊x ^ θ⌋₊, ELarge x ⌊Real.log x ^ B⌋₊ q ≤
      C * x / Real.log x ^ A

end ElliottHalberstam
