import Mathlib
import Definitions.Def_Rudin_Continuum_Strips

open Set Metric Topology
open Erdos910
open Erdos910.Rudin
open Erdos910.Rudin.Plane
open Erdos910.Rudin.Chains
open Erdos910.Rudin.RudinSeq(Section)

theorem Erdos910.Rudin.Plane.side_subset {U : Section Q} {S A B OA OB : Set E} (hA : A = Q.I ∩ OA) (hB : B = Q.I ∩ OB)
    (hOA : IsOpen OA) (hOB : IsOpen OB) (hdisj : Disjoint A B) (hAB : U.carrier \ S = A ∪ B)
    {e ε : ℝ} (hε : 0 < ε) (hε2 : ε ≤ 1 / 2) (he : e = U.i ∨ e = U.j + 1)
    (hnoS : ∀ x ∈ Ioo (U.i : ℝ) (U.j + 1) ∩ Ioo (e - ε) (e + ε), ∀ y ∈ heights U,
      (stage U.k).φ (x, y) ∉ S)
    (hcl : ∀ y ∈ heights U, (stage U.k).φ (e, y) ∈ closure A) :
    ∀ x ∈ Ioo (U.i : ℝ) (U.j + 1) ∩ Ioo (e - ε) (e + ε), ∀ y ∈ heights U,
      (stage U.k).φ (x, y) ∈ A := by sorry
