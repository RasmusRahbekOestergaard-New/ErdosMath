import Mathlib
import Definitions.Def_Rudin_Separators

open Set Topology
open Erdos910
open Erdos910.Rudin
variable {E : Type*} [TopologicalSpace E]

theorem Erdos910.Rudin.isSeparator_iff [T5Space E] {K F : Set E} :
    IsSeparator K F ↔ IsClosed F ∧ F ⊆ K ∧ ¬ IsPreconnected (K \ F) := by sorry
