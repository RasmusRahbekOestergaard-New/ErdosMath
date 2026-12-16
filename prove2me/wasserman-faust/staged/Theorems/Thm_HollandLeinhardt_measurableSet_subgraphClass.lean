import Mathlib
import Definitions.Def_HL_Census

open Finset MeasureTheory ProbabilityTheory
open HollandLeinhardt
variable {g : ℕ}
variable {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)

theorem HollandLeinhardt.measurableSet_subgraphClass {k : ℕ} {X : Ω → Fin g → Fin g → Bool}
    (hX : ∀ i j, Measurable fun ω => X ω i j) (K : Finset (Fin g)) (u : IsoClass k) :
    MeasurableSet {ω | subgraphClass k X ω K = u} := by sorry
