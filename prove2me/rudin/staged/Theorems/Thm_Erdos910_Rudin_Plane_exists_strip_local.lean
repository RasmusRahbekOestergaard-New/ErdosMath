import Mathlib
import Definitions.Def_Rudin_Continuum_Strips

open Set Metric Topology
open Erdos910
open Erdos910.Rudin
open Erdos910.Rudin.Plane
open Erdos910.Rudin.Chains
open Erdos910.Rudin.RudinSeq(Section)

theorem Erdos910.Rudin.Plane.exists_strip_local (V : Section Q) {p : E} (hp : p ∈ V.carrier) {O : Set E}
    (hO : IsOpen O) (hpO : p ∈ O) :
    ∃ X : Section Q, X.IsStrip V ∧ ∀ q ∈ X.carrier, ∃ C : Set E, IsPreconnected C ∧ q ∈ C ∧
      C ⊆ X.carrier ∧ (C ∩ O).Nonempty := by sorry
