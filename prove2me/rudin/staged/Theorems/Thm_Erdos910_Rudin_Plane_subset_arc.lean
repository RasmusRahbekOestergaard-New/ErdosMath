import Mathlib
import Definitions.Def_Rudin_Continuum_Strips

open Set Metric Topology
open Erdos910
open Erdos910.Rudin
open Erdos910.Rudin.Plane
open Erdos910.Rudin.Chains
open Erdos910.Rudin.RudinSeq(Section)

theorem Erdos910.Rudin.Plane.subset_arc (W : Section Q) {C : Set E} (hC : IsPreconnected C) (hCW : C ⊆ W.carrier)
    {x y : ℝ} (hy : y ∈ heights W) (hxC : (stage W.k).φ (x, y) ∈ C)
    (hx : x ∈ Icc (W.i : ℝ) (W.j + 1)) : C ⊆ arc W y := by sorry
