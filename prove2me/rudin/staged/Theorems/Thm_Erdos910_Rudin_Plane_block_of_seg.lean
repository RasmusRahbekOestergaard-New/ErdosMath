import Mathlib
import Definitions.Def_Rudin_Continuum_Case2Tools

open Set Metric Topology
open Erdos910
open Erdos910.Rudin
open Erdos910.Rudin.Plane
open Erdos910.Rudin.Chains
open Erdos910.Rudin.RudinSeq(Section)

theorem Erdos910.Rudin.Plane.block_of_seg {P₁ P₂ O₁ O₂ : Set E} (hO₁ : IsOpen O₁) (hP₁ : P₁ = Q.I ∩ O₁)
    (hO₂ : IsOpen O₂) (hP₂ : P₂ = Q.I ∩ O₂) {Y U : Section Q} {t x₁ x₂ : ℝ}
    (ht : t ∈ heights Y) (h1 : (Y.i : ℝ) < x₁) (h12 : x₁ < x₂) (h2 : x₂ < Y.j + 1)
    (hc1 : (stage Y.k).φ (x₁, t) ∈ P₁) (hc2 : (stage Y.k).φ (x₂, t) ∈ P₂)
    (hseg : ∀ x ∈ Icc x₁ x₂, (stage Y.k).φ (x, t) ∈ U.carrier) :
    ∃ V Z : Section Q, Z.IsStrip Y ∧ V.IsBlock Z ∧ V.carrier ⊆ U.carrier ∧
      ((V.end0 ⊆ P₁ ∧ V.end1 ⊆ P₂) ∨ (V.end0 ⊆ P₂ ∧ V.end1 ⊆ P₁)) := by sorry
