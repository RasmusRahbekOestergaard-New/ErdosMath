import Mathlib
import Definitions.Def_Rudin_Separators

open Set Topology
open Erdos910
open Erdos910.Rudin
variable {E : Type*} [TopologicalSpace E]

theorem Erdos910.Rudin.inter_separator_nonempty_of_isPreconnected {K N F : Set E} (hN : IsPreconnected N)
    (hNK : N ⊆ K) (hdense : K ⊆ closure N) (hF : IsSeparator K F) : (N ∩ F).Nonempty := by sorry
