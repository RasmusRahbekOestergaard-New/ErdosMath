import Mathlib
import Definitions.Def_Rudin_Continuum_Indec

open Set Metric Topology
open Erdos910
open Erdos910.Rudin
variable {E : Type} [MetricSpace E]
open Erdos910.Rudin.RudinSeq
variable (Q : RudinSeq E)

theorem Erdos910.Rudin.RudinSeq.I_subset_of_forall_link {C : Set E} (hC : IsClosed C)
    (h : ∀ N, ∃ n ≥ N, ∀ i < (Q.Γ n).len, (C ∩ (Q.Γ n).link i).Nonempty) : Q.I ⊆ C := by sorry
