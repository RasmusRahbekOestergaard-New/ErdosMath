import Mathlib
import Definitions.Def_Rudin_Continuum_Strips

open Set Metric Topology
open Erdos910
open Erdos910.Rudin
open Erdos910.Rudin.Plane
open Erdos910.Rudin.Chains
open Erdos910.Rudin.RudinSeq(Section)
variable (U : Section Q) {d : ℕ} {pc : Piece}
  (h : IsPiece (base planeHomeomorph) (U.k + 1) d U.i (U.j + 1) pc)
include h

theorem Erdos910.Rudin.Plane.pieceSection_point {x y : ℝ} (hx : x ∈ Icc (pc.c : ℝ) pc.e)
    (hy : y ∈ heights (pieceSection U h)) :
    (stage (pieceSection U h).k).φ (x, y) = (stage U.k).φ (pc.hor x, pc.hgt y) ∧
      pc.hgt y ∈ heights U := by sorry
