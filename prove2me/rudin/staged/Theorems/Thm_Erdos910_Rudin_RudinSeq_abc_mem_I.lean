import Mathlib
import Definitions.Def_Rudin_Continuum_Indec

open Set Metric Topology
open Erdos910
open Erdos910.Rudin
variable {E : Type} [MetricSpace E]
open Erdos910.Rudin.RudinSeq
variable (Q : RudinSeq E)

theorem Erdos910.Rudin.RudinSeq.abc_mem_I : Q.a ∈ Q.I ∧ Q.b ∈ Q.I ∧ Q.c ∈ Q.I := by sorry
