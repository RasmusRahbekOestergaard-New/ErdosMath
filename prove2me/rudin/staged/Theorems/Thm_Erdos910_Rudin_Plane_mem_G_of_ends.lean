import Mathlib
import Definitions.Def_Rudin_Continuum_Chart

open Set Metric Topology
open Erdos910
open Erdos910.Rudin
open Erdos910.Rudin.Plane
open Erdos910.Rudin.Chains
open Erdos910.Rudin.RudinSeq(Section)

theorem Erdos910.Rudin.Plane.mem_G_of_ends {S O₁ O₂ : Set E} (hSc : IsClosed S) (hO₁ : IsOpen O₁) (hO₂ : IsOpen O₂)
    (hd : Disjoint O₁ O₂) (hcov : Q.I \ S ⊆ O₁ ∪ O₂) {W : Section Q} (h₀ : W.end0 ⊆ O₁ \ S)
    (h₁ : W.end1 ⊆ O₂ \ S) : W ∈ Q.G S := by sorry
