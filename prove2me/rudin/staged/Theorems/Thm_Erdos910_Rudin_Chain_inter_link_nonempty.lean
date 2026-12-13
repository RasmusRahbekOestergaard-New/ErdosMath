import Mathlib
import Definitions.Def_Rudin_Continuum_Indec

open Set Metric Topology
open Erdos910
open Erdos910.Rudin
variable {E : Type} [MetricSpace E]
open Erdos910.Rudin.Chain
variable (Γ : Chain E)

theorem Erdos910.Rudin.Chain.inter_link_nonempty {C : Set E} (hC : IsPreconnected C) (hCs : C ⊆ Γ.star) {i j k : ℕ}
    (hj : j < Γ.len) (hik : i ≤ k) (hkj : k ≤ j) (hi' : (C ∩ Γ.link i).Nonempty)
    (hj' : (C ∩ Γ.link j).Nonempty) : (C ∩ Γ.link k).Nonempty := by sorry
