import Mathlib
import Definitions.Def_HL_Census

open Finset MeasureTheory ProbabilityTheory
open HollandLeinhardt
variable {g : ℕ}
variable {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
theorem solution {k : ℕ} {X : Ω → Fin g → Fin g → Bool}
    (hX : ∀ i j, Measurable fun ω => X ω i j) (K : Finset (Fin g)) (u : IsoClass k) :
    MeasurableSet {ω | subgraphClass k X ω K = u} := by
  have hm : Measurable fun ω => induced k (X ω) K := by
    unfold induced
    split_ifs with h
    · exact measurable_pi_lambda _ fun a => measurable_pi_lambda _ fun b => hX _ _
    · exact measurable_const
  exact hm (Set.toFinite {A : Digraph k | (⟦A⟧ : IsoClass k) = u}).measurableSet
