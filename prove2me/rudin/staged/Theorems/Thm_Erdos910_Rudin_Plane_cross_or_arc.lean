import Mathlib
import Definitions.Def_Rudin_Continuum_Case2Tools

open Set Metric Topology
open Erdos910
open Erdos910.Rudin
open Erdos910.Rudin.Plane
open Erdos910.Rudin.Chains
open Erdos910.Rudin.RudinSeq(Section)

theorem Erdos910.Rudin.Plane.cross_or_arc {S D F OD OF : Set E} (hSc : IsClosed S) (hOD : IsOpen OD)
    (hD : D = Q.I ∩ OD) (hOF : IsOpen OF) (hF : F = Q.I ∩ OF) (hDF : Disjoint D F)
    (hcov : Q.I \ S ⊆ D ∪ F)
    (hsplit : ∀ R : Section Q, (R.carrier ∩ S).Nonempty →
      (D ∩ R.carrier).Nonempty ∧ (F ∩ R.carrier).Nonempty)
    {U : Section Q} (hUS : S ∩ closure U.carrier ⊆ U.carrier) (Y : Section Q) {t xs : ℝ}
    (ht : t ∈ heights Y) (hxs : xs ∈ Ioo (Y.i : ℝ) (Y.j + 1)) (hs : (stage Y.k).φ (xs, t) ∈ S)
    (hsU : (stage Y.k).φ (xs, t) ∈ U.carrier) :
    Cross Y U D F ∨ ∀ x ∈ Ioo (Y.i : ℝ) (Y.j + 1), (stage Y.k).φ (x, t) ∈ S := by sorry
