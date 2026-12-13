import Mathlib
import Definitions.Def_Rudin_Continuum_Case2Tools

open Set Metric Topology
open Erdos910
open Erdos910.Rudin
open Erdos910.Rudin.Plane
open Erdos910.Rudin.Chains
open Erdos910.Rudin.RudinSeq(Section)

theorem Erdos910.Rudin.Plane.isSeparator_inter {S D F : Set E} (hSc : IsClosed S) (V : Section Q)
    (hDF : Disjoint (closure D) F) (hDF' : Disjoint D (closure F)) (hDS : Disjoint D S)
    (hFS : Disjoint F S) (hcov : V.carrier \ S ⊆ D ∪ F) (h0 : V.end0 ⊆ D) (h1 : V.end1 ⊆ F) :
    IsSeparator Q.I (S ∩ V.carrier) := by sorry
