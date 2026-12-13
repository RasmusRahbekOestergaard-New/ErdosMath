import Mathlib
import Definitions.Def_Rudin_Continuum_Indec

open Set Metric Topology
open Erdos910
open Erdos910.Rudin
variable {E : Type} [MetricSpace E]
open Erdos910.Rudin.Chain
variable (Γ : Chain E)
variable {Γ}

theorem Erdos910.Rudin.Chain.IsType.inter_link_nonempty {x y z : E} (h : Γ.IsType x y z) {C : Set E}
    (hC : IsPreconnected C) (hCs : C ⊆ Γ.star) (hx : x ∈ C) (hz : z ∈ C) {k : ℕ}
    (hk : k < Γ.len) : (C ∩ Γ.link k).Nonempty := by sorry
