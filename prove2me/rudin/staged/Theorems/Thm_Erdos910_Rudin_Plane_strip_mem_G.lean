import Mathlib
import Definitions.Def_Rudin_Continuum_Strips

open Set Metric Topology
open Erdos910
open Erdos910.Rudin
open Erdos910.Rudin.Plane
open Erdos910.Rudin.Chains
open Erdos910.Rudin.RudinSeq(Section)

theorem Erdos910.Rudin.Plane.strip_mem_G {S : Set E} {U V : Section Q} (hU : U ∈ Q.G S) (hV : V.IsStrip U) :
    V ∈ Q.G S := by sorry
