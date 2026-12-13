import Mathlib
import Definitions.Def_Rudin_Continuum_L3Tools

open Set Metric Topology
open Erdos910
open Erdos910.Rudin
open Erdos910.Rudin.Plane
open Erdos910.Rudin.Chains
open Erdos910.Rudin.RudinSeq(Section)
variable {U : Section Q}

theorem Erdos910.Rudin.Plane.exists_B_point {S B : Set E} (hSc : IsClosed S) {β : Box} (hβ : β.Ok U)
    (hG : GB U S β) (hlam : ∀ W ∈ Q.G S, (W.carrier ∩ B).Nonempty) {O' : Set ℝ}
    (hO' : RelOpen U O') (hOC : O' ⊆ β.C) {y₀ : ℝ} (hy₀ : y₀ ∈ O') :
    ∃ x y, x ∈ Ioo β.a β.b ∧ y ∈ O' ∧ (stage U.k).φ (x, y) ∈ B := by sorry
