import Mathlib
import Definitions.Def_Rudin_Continuum_L3Tools

open Set Metric Topology
open Erdos910
open Erdos910.Rudin
open Erdos910.Rudin.Plane
open Erdos910.Rudin.Chains
open Erdos910.Rudin.RudinSeq(Section)
variable {U : Section Q}

theorem Erdos910.Rudin.Plane.GB_of_part {S : Set E} {X : Section Q} (hXG : X ∈ Q.G S) {Z : Box} {O : Set E}
    (hO : IsOpen O) (hreg : Z.reg U = X.carrier ∩ O) (he : Z.e0 U ∪ Z.e1 U ⊆ O)
    (hor : (Z.e0 U ⊆ X.end0 ∧ Z.e1 U ⊆ X.end1) ∨ (Z.e0 U ⊆ X.end1 ∧ Z.e1 U ⊆ X.end0)) :
    GB U S Z := by sorry
