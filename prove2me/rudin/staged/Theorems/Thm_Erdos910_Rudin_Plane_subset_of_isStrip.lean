import Mathlib
import Definitions.Def_Rudin_Continuum_Strips

open Set Metric Topology
open Erdos910
open Erdos910.Rudin
open Erdos910.Rudin.Plane
open Erdos910.Rudin.Chains
open Erdos910.Rudin.RudinSeq(Section)

theorem Erdos910.Rudin.Plane.subset_of_isStrip {X X' : Section Q} (h : X'.IsStrip X) {C : Set E} (hC : IsPreconnected C)
    (hCX : C ⊆ X.carrier) (hne : (C ∩ X'.carrier).Nonempty) : C ⊆ X'.carrier := by sorry
