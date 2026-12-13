import Mathlib
import Definitions.Def_Rudin_Continuum_Boxes

open Set Metric Topology
open Erdos910
open Erdos910.Rudin
open Erdos910.Rudin.Plane
open Erdos910.Rudin.Chains
open Erdos910.Rudin.RudinSeq(Section)
variable {U : Section Q} {S : Set E} {β : Box} {A' B' : Set E}

theorem Erdos910.Rudin.Plane.seg_side (hβ : β.Ok U) (hsp : Split U S β A' B') {y : ℝ} (hy : y ∈ β.C) {s₁ s₂ : ℝ}
    (hs₁ : β.a ≤ s₁) (hs₂ : s₂ ≤ β.b)
    (hS : ∀ x ∈ Ioo s₁ s₂, (stage U.k).φ (x, y) ∉ S) :
    (∀ x ∈ Ioo s₁ s₂, (stage U.k).φ (x, y) ∈ A') ∨
      (∀ x ∈ Ioo s₁ s₂, (stage U.k).φ (x, y) ∈ B') := by sorry
