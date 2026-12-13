import Mathlib
import Definitions.Def_Rudin_Continuum_Case2Tools

open Set Metric Topology
open Erdos910
open Erdos910.Rudin
open Erdos910.Rudin.Plane
open Erdos910.Rudin.Chains
open Erdos910.Rudin.RudinSeq(Section)

theorem Erdos910.Rudin.Plane.cross_of_seg {S P P' OP : Set E} (hOP : IsOpen OP) (hP : P = Q.I ∩ OP)
    (hPP' : Disjoint P P')
    (hsplit : ∀ R : Section Q, (R.carrier ∩ S).Nonempty → (P' ∩ R.carrier).Nonempty)
    (U Y : Section Q) {t xs xp : ℝ} (ht : t ∈ heights Y) (hxs : xs ∈ Ioo (Y.i : ℝ) (Y.j + 1))
    (hxp : xp ∈ Ioo (Y.i : ℝ) (Y.j + 1)) (hs : (stage Y.k).φ (xs, t) ∈ S)
    (hp : (stage Y.k).φ (xp, t) ∈ P) (hseg : ∀ x ∈ uIcc xs xp, (stage Y.k).φ (x, t) ∈ U.carrier) :
    Cross Y U P P' := by sorry
