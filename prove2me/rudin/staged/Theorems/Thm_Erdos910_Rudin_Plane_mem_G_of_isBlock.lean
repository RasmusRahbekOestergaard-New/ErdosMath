import Mathlib
import Definitions.Def_Rudin_Continuum_Strips

open Set Metric Topology
open Erdos910
open Erdos910.Rudin
open Erdos910.Rudin.Plane
open Erdos910.Rudin.Chains
open Erdos910.Rudin.RudinSeq(Section)

theorem Erdos910.Rudin.Plane.mem_G_of_isBlock {S : Set E} (hS : IsSeparator Q.I S) {U V : Section Q}
    (hU : U ∈ Q.G S) (hUV : U.IsBlock V) : V ∈ Q.G (S ∩ U.carrier) := by sorry
