import Mathlib
import Definitions.Def_Rudin_Continuum_L3Tools

open Set Metric Topology
open Erdos910
open Erdos910.Rudin
open Erdos910.Rudin.Plane
open Erdos910.Rudin.Chains
open Erdos910.Rudin.RudinSeq(Section)
variable {U : Section Q}

theorem Erdos910.Rudin.Plane.mem_G_of_parts {W : Section Q} {S P₀ P₁ : Set E} (hP0 : ∃ O, IsOpen O ∧ P₀ = Q.I ∩ O)
    (hP1 : ∃ O, IsOpen O ∧ P₁ = Q.I ∩ O) (hd : Disjoint P₀ P₁) (hSP : Disjoint S (P₀ ∪ P₁))
    (hcov : W.carrier \ S ⊆ P₀ ∪ P₁) (hS : Disjoint S W.ends)
    (h0 : W.end0 ⊆ closure (W.carrier ∩ P₀)) (h1 : W.end1 ⊆ closure (W.carrier ∩ P₁)) :
    W ∈ Q.G S := by sorry
