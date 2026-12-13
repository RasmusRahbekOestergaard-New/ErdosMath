import Mathlib
import Definitions.Def_Rudin_Continuum_Indec

open Set Metric Topology
open Erdos910
open Erdos910.Rudin
variable {E : Type} [MetricSpace E]
open Erdos910.Rudin.RudinSeq
variable (Q : RudinSeq E)

theorem Erdos910.Rudin.RudinSeq.eq_I_of_two {C : Set E} (hC : IsClosed C) (hpc : IsPreconnected C) (hCI : C ⊆ Q.I)
    (h : (Q.a ∈ C ∧ Q.b ∈ C) ∨ (Q.b ∈ C ∧ Q.c ∈ C) ∨ (Q.a ∈ C ∧ Q.c ∈ C)) : C = Q.I := by sorry
