import Mathlib
import Definitions.Def_Rudin_Continuum_Boxes

open Set Metric Topology
open Erdos910
open Erdos910.Rudin
open Erdos910.Rudin.Plane
open Erdos910.Rudin.Chains
open Erdos910.Rudin.RudinSeq(Section)
variable {U : Section Q} {S : Set E} {β : Box} {A' B' : Set E}

theorem Erdos910.Rudin.Plane.resolve (hSc : IsClosed S) (hβ : β.Ok U) (hG : GB U S β) {x y : ℝ}
    (hx : x ∈ Icc β.a β.b) (hy : y ∈ β.C) (hq : (stage U.k).φ (x, y) ∉ S) {F : Set ℝ}
    (hF : F.Finite) (hyF : y ∉ F) :
    ∃ β' : Box, β'.Ok U ∧ GB U S β' ∧ IsClosed β'.C ∧ y ∈ β'.C ∧ β'.C ⊆ β.C ∧
      Disjoint β'.C F ∧ β.a ≤ β'.a ∧ β'.b ≤ β.b ∧ x ∉ Icc β'.a β'.b := by sorry
