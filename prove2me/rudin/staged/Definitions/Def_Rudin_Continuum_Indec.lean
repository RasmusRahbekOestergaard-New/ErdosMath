import Mathlib
import Definitions.Def_Rudin_Continuum_Defs

open Set Metric Topology

namespace Erdos910.Rudin

variable {E : Type} [MetricSpace E]

namespace Chain

variable (Γ : Chain E)

variable {Γ}

theorem IsType.ends {x y z : E} (h : Γ.IsType x y z) :
    (x ∈ Γ.link 0 ∧ z ∈ Γ.link (Γ.len - 1)) ∨ (z ∈ Γ.link 0 ∧ x ∈ Γ.link (Γ.len - 1)) := by
  rcases h.1 with ⟨hx, hz⟩ | ⟨hz, hx⟩
  · exact Or.inl ⟨interior_subset hx, interior_subset hz⟩
  · exact Or.inr ⟨interior_subset hz, interior_subset hx⟩

end Chain

namespace RudinSeq

variable (Q : RudinSeq E)

end RudinSeq

end Erdos910.Rudin
