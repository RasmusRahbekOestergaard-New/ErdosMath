import Mathlib
import Definitions.Def_Rudin_Continuum_Product

open Set Metric Topology Fin.CommRing
open Erdos910
open Erdos910.Rudin
open Erdos910.Rudin.RudinSeq
variable {E : Type} [MetricSpace E] (Q : RudinSeq E)

theorem Erdos910.Rudin.RudinSeq.I_inter_link_nonempty (n : ℕ) {i : ℕ} (hi : i < (Q.Γ n).len) :
    (Q.I ∩ (Q.Γ n).link i).Nonempty := by sorry
