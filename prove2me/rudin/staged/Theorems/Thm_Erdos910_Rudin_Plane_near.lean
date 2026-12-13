import Mathlib
import Definitions.Def_Rudin_Continuum_Case2Tools

open Set Metric Topology
open Erdos910
open Erdos910.Rudin
open Erdos910.Rudin.Plane
open Erdos910.Rudin.Chains
open Erdos910.Rudin.RudinSeq(Section)

theorem Erdos910.Rudin.Plane.near (Y : Section Q) {P O : Set E} (hO : IsOpen O) (hP : P = Q.I ∩ O) {x₀ t₀ : ℝ}
    (hx₀ : x₀ ∈ Icc (Y.i : ℝ) (Y.j + 1)) (ht₀ : t₀ ∈ heights Y)
    (h : (stage Y.k).φ (x₀, t₀) ∈ P) :
    ∃ δ > 0, ∀ x ∈ Icc (Y.i : ℝ) (Y.j + 1), ∀ y ∈ heights Y, |x - x₀| < δ → |y - t₀| < δ →
      (stage Y.k).φ (x, y) ∈ P := by sorry
