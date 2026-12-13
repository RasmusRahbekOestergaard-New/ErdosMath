import Mathlib
import Definitions.Def_Rudin_Continuum_Chart

open Set Metric Topology
open Erdos910
open Erdos910.Rudin
open Erdos910.Rudin.Plane
open Erdos910.Rudin.Chains
open Erdos910.Rudin.RudinSeq(Section)

theorem Erdos910.Rudin.Plane.eq_of_mem_interior_link {k l l' : ℕ} (hl : l < (stage k).L) (hl' : l' < (stage k).L)
    {z : E} (hz : z ∈ interior ((Q.Γ k).link l)) (hz' : z ∈ (Q.Γ k).link l') : l' = l := by sorry
