import Mathlib
import Definitions.Def_HL_Census

open Finset MeasureTheory ProbabilityTheory

namespace HollandLeinhardt

variable {g : ℕ}

variable {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)

/-- The mutual dyad `i ⇄ j`. -/
def dyadMutual : IsoClass 2 := ⟦fun _ _ => true⟧
/-- The asymmetric dyad `i → j`. -/
def dyadAsym : IsoClass 2 := ⟦fun a b => decide (a < b)⟧
/-- The null dyad. -/
def dyadNull : IsoClass 2 := ⟦fun _ _ => false⟧

variable [IsProbabilityMeasure μ] {X : Ω → Fin g → Fin g → Bool}
  (hX : ∀ i j, Measurable fun ω => X ω i j)
include hX

end HollandLeinhardt
