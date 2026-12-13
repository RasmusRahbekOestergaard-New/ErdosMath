import Mathlib
import Definitions.Def_Rudin_Continuum_Strips

open Set Metric Topology
open Erdos910
open Erdos910.Rudin
open Erdos910.Rudin.Plane
open Erdos910.Rudin.Chains
open Erdos910.Rudin.RudinSeq(Section)

theorem Erdos910.Rudin.Plane.exists_disjoint_strips (U V : Section Q) :
    ∃ (n : ℕ) (W : Fin n → Section Q), (∀ m, (W m).IsStrip V) ∧
      Pairwise (fun m m' => Disjoint (W m).carrier (W m').carrier) ∧
      U.carrier ∩ V.carrier ⊆ ⋃ m, (W m).carrier ∧
      ∀ m (Y Z : Section Q), Y.IsStrip (W m) → Z.IsStrip U →
        (∀ Z' : Section Q, Z'.IsStrip Z → (Z'.carrier ∩ Y.carrier).Nonempty) →
        Z.carrier ∩ (W m).carrier = Z.carrier ∩ Y.carrier := by sorry
