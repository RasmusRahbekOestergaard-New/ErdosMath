import Mathlib

open Set Topology

namespace Erdos910.Rudin

variable {E : Type*} [TopologicalSpace E]

/-- `F` is a separator of `K`: `F` is a closed subset of `K` and `K \ F` is covered by two
disjoint open sets, each of which meets `K \ F`. (This is Rudin's "separating set", see
`isSeparator_iff`.) -/
def IsSeparator (K F : Set E) : Prop :=
  IsClosed F ∧ F ⊆ K ∧ ∃ U V : Set E, IsOpen U ∧ IsOpen V ∧ Disjoint U V ∧
    K \ F ⊆ U ∪ V ∧ ((K \ F) ∩ U).Nonempty ∧ ((K \ F) ∩ V).Nonempty

end Erdos910.Rudin
