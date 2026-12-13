import Mathlib
import Definitions.Def_Rudin_Separators

open Set Topology
open Erdos910
open Erdos910.Rudin
variable {E : Type*} [TopologicalSpace E]

theorem Erdos910.Rudin.isPreconnected_of_forall_separator [T5Space E] {K N : Set E} (hK : IsClosed K)
    (hNK : N ⊆ K) (h : ∀ F, IsSeparator K F → (N ∩ F).Nonempty) : IsPreconnected N := by sorry
