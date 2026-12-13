import Mathlib
import Definitions.Def_Rudin_Continuum_L3Tools

open Set Metric Topology
open Erdos910
open Erdos910.Rudin
open Erdos910.Rudin.Plane
open Erdos910.Rudin.Chains
open Erdos910.Rudin.RudinSeq(Section)

theorem Erdos910.Rudin.Plane.exists_section_mem {p : E} (hp : p ∈ Q.I) (hpb : p ∉ Q.bad) :
    ∃ W : Section Q, p ∈ W.carrier := by sorry
