import Mathlib
import Definitions.Def_Rudin_Continuum_Strips

open Set Metric Topology
open Erdos910
open Erdos910.Rudin
open Erdos910.Rudin.Plane
open Erdos910.Rudin.Chains
open Erdos910.Rudin.RudinSeq(Section)

theorem Erdos910.Rudin.Plane.inter_subset_of_ge {U V Y Z : Section Q} {d : ℕ} (hd : U.k = V.k + d) {pc : Piece}
    (hpc : pc ∈ pieces (base planeHomeomorph) (V.k + 1) V.i (V.j + 1) d)
    (hY : Y.IsStrip (pieceSection V (isPiece_of_mem (Section.runI V) d pc hpc)))
    (hZ : Z.IsStrip U)
    (hmeet : ∀ Z' : Section Q, Z'.IsStrip Z → (Z'.carrier ∩ Y.carrier).Nonempty) :
    Z.carrier ∩ (pieceSection V (isPiece_of_mem (Section.runI V) d pc hpc)).carrier ⊆
      Y.carrier := by sorry
