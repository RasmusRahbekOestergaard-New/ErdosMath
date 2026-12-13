import Mathlib
import Definitions.Def_Rudin_Continuum_L3Tools

open Set Metric Topology
open Erdos910
open Erdos910.Rudin
open Erdos910.Rudin.Plane
open Erdos910.Rudin.Chains
open Erdos910.Rudin.RudinSeq(Section)
variable {U : Section Q}

theorem Erdos910.Rudin.Plane.relOpen_of_region {C : Set ℝ} (hCH : C ⊆ heights U) {x₁ x₂ : ℝ}
    (h1 : (U.i : ℝ) ≤ x₁) (h12 : x₁ < x₂) (h2 : x₂ ≤ U.j + 1) {O : Set E} (hO : IsOpen O)
    (hR : Q.I ∩ O = (stage U.k).φ '' (Ioo x₁ x₂ ×ˢ C)) : RelOpen U C := by sorry
