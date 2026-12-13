import Mathlib
import Definitions.Def_Rudin_Separators

open Set Metric Topology

namespace Erdos910.Rudin

variable {E : Type*} [MetricSpace E]

/-- A continuum: a compact connected set. -/
def IsContinuum (C : Set E) : Prop := IsCompact C ∧ IsConnected C

/-- The composant of `p` in `K`: the union of all proper subcontinua of `K` containing `p`. -/
def composant (K : Set E) (p : E) : Set E :=
  ⋃₀ {C | IsContinuum C ∧ p ∈ C ∧ C ⊆ K ∧ C ≠ K}

/-- `K` is an indecomposable continuum: it is not the union of two proper subcontinua. -/
def IsIndecomposable (K : Set E) : Prop :=
  IsContinuum K ∧ ∀ A B, IsContinuum A → IsContinuum B → A ∪ B = K → A = K ∨ B = K

variable {K : Set E} {p q : E}

end Erdos910.Rudin
