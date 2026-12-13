import Mathlib
import Definitions.Def_Rudin_Continuum_Strips

open Set Metric Topology
open Erdos910
open Erdos910.Rudin
open Erdos910.Rudin.Plane
open Erdos910.Rudin.Chains
open Erdos910.Rudin.RudinSeq(Section)

theorem Erdos910.Rudin.Plane.coords_of_le {W V : Section Q} {d : ℕ} (hd : V.k = W.k + d) {x y : ℝ}
    (hx : x ∈ Ioo (V.i : ℝ) (V.j + 1)) (hy : y ∈ heights V)
    (hW : (stage V.k).φ (x, y) ∈ W.carrier) :
    ∃ pc ∈ pieces (base planeHomeomorph) (W.k + 1) W.i (W.j + 1) d,
      x ∈ Icc (pc.c : ℝ) pc.e ∧ pc.hor x ∈ Ioo (W.i : ℝ) (W.j + 1) ∧ pc.hgt y ∈ heights W ∧
      (stage V.k).φ (x, y) = (stage W.k).φ (pc.hor x, pc.hgt y) := by sorry
