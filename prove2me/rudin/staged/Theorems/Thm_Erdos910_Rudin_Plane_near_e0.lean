import Mathlib
import Definitions.Def_Rudin_Continuum_Boxes

open Set Metric Topology
open Erdos910
open Erdos910.Rudin
open Erdos910.Rudin.Plane
open Erdos910.Rudin.Chains
open Erdos910.Rudin.RudinSeq(Section)
variable {U : Section Q} {S : Set E} {β : Box} {A' B' : Set E}

theorem Erdos910.Rudin.Plane.near_e0 (hSc : IsClosed S) (hβ : β.Ok U) (hSe : Disjoint S (β.e0 U ∪ β.e1 U))
    (hsp : Split U S β A' B') {y : ℝ} (hy : y ∈ β.C) :
    ∃ η > 0, ∀ x ∈ Ioo β.a (β.a + η), ∀ y' ∈ β.C, |y' - y| < η →
      (stage U.k).φ (x, y') ∈ A' := by sorry
