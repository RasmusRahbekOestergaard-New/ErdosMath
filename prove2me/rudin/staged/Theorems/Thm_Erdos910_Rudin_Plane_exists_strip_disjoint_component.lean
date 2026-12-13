import Mathlib
import Definitions.Def_Rudin_Continuum_Strips

open Set Metric Topology
open Erdos910
open Erdos910.Rudin
open Erdos910.Rudin.Plane
open Erdos910.Rudin.Chains
open Erdos910.Rudin.RudinSeq(Section)

theorem Erdos910.Rudin.Plane.exists_strip_disjoint_component (U W : Section Q) {x : E} (hx : x ∈ W.carrier) :
    ∃ V : Section Q, V.IsStrip U ∧ Disjoint V.carrier (connectedComponentIn W.carrier x) := by sorry
