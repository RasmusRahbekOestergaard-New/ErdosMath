import Mathlib
import Definitions.Def_Rudin_Continuum_Strips

open Set Metric Topology
open Erdos910
open Erdos910.Rudin
open Erdos910.Rudin.Plane
open Erdos910.Rudin.Chains
open Erdos910.Rudin.RudinSeq(Section)

theorem Erdos910.Rudin.Plane.inter_subset_of_le {U V Y Z : Section Q} (hk : U.k ≤ V.k) (hY : Y.IsStrip V)
    (hZ : Z.IsStrip U)
    (hmeet : ∀ Z' : Section Q, Z'.IsStrip Z → (Z'.carrier ∩ Y.carrier).Nonempty) :
    Z.carrier ∩ V.carrier ⊆ Y.carrier := by sorry
