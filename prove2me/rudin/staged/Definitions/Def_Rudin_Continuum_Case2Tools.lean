import Mathlib
import Definitions.Def_Rudin_Continuum_Lemma3

open Set Metric Topology

namespace Erdos910.Rudin

noncomputable section

section exit

variable {X : Type} [TopologicalSpace X]

end exit

section sep

variable {X : Type} [TopologicalSpace X]

end sep

namespace Plane

open Chains
open RudinSeq (Section)

/-- A horizontal segment of `Y`, inside `U`, from a point of `P` to a point of `P'`. -/
def Cross (Y U : Section Q) (P P' : Set E) : Prop :=
  ∃ t ∈ heights Y, ∃ x₁ x₂ : ℝ, (Y.i : ℝ) < x₁ ∧ x₁ < x₂ ∧ x₂ < Y.j + 1 ∧
    (((stage Y.k).φ (x₁, t) ∈ P ∧ (stage Y.k).φ (x₂, t) ∈ P') ∨
      ((stage Y.k).φ (x₁, t) ∈ P' ∧ (stage Y.k).φ (x₂, t) ∈ P)) ∧
    ∀ x ∈ Icc x₁ x₂, (stage Y.k).φ (x, t) ∈ U.carrier

end Plane

end

end Erdos910.Rudin
