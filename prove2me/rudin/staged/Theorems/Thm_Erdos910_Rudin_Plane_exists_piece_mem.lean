import Mathlib
import Definitions.Def_Rudin_Continuum_Strips

open Set Metric Topology
open Erdos910
open Erdos910.Rudin
open Erdos910.Rudin.Plane
open Erdos910.Rudin.Chains
open Erdos910.Rudin.RudinSeq(Section)

theorem Erdos910.Rudin.Plane.exists_piece_mem (V : Section Q) (d : ℕ) {q : E} (hq : q ∈ V.carrier) :
    ∃ pc ∈ pieces (base planeHomeomorph) (V.k + 1) V.i (V.j + 1) d,
      ∀ h : IsPiece (base planeHomeomorph) (V.k + 1) d V.i (V.j + 1) pc,
        q ∈ (pieceSection V h).carrier := by sorry
