import Mathlib
import Definitions.Def_Rudin_Continuum_Product

open Set Metric Topology
open Erdos910
open Erdos910.Rudin
open Erdos910.Rudin.Plane
open Erdos910.Rudin.Chains
open Erdos910.Rudin.RudinSeq(Section)

theorem Erdos910.Rudin.Plane.inter_closure_eq {S : Set E} {U : Section Q} (hU : U ∈ Q.G S) :
    S ∩ closure U.carrier = S ∩ U.carrier := by sorry
