import Mathlib
import Definitions.Def_Rudin_Continuum_Case2Tools

open Set Metric Topology
open Erdos910
open Erdos910.Rudin
open Erdos910.Rudin.Plane
open Erdos910.Rudin.Chains
open Erdos910.Rudin.RudinSeq(Section)

theorem Erdos910.Rudin.Plane.tube (Y : Section Q) {a b t : ℝ} (ha : (Y.i : ℝ) ≤ a) (hb : b ≤ Y.j + 1)
    (ht : t ∈ Icc (0 : ℝ) 1) {O : Set E} (hO : IsOpen O)
    (h : ∀ x ∈ Icc a b, (stage Y.k).φ (x, t) ∈ O) :
    ∃ δ > 0, ∀ x ∈ Icc a b, ∀ y ∈ Icc (0 : ℝ) 1, |y - t| < δ → (stage Y.k).φ (x, y) ∈ O := by sorry
