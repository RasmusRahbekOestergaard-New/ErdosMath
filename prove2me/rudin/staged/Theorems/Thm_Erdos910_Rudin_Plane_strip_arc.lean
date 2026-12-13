import Mathlib
import Definitions.Def_Rudin_Continuum_Strips

open Set Metric Topology
open Erdos910
open Erdos910.Rudin
open Erdos910.Rudin.Plane
open Erdos910.Rudin.Chains
open Erdos910.Rudin.RudinSeq(Section)

theorem Erdos910.Rudin.Plane.strip_arc {U V : Section Q} (hV : V.IsStrip U) {t : ℝ} (ht : t ∈ heights U)
    (h : ∃ s ∈ heights V, ∃ x ∈ Icc (V.i : ℝ) (V.j + 1), (stage V.k).φ (x, s) ∈ closure (arc U t)) :
    arc U t ⊆ V.carrier ∧
      (((stage U.k).φ ((U.i : ℝ), t) ∈ V.end0 ∧ (stage U.k).φ ((U.j : ℝ) + 1, t) ∈ V.end1) ∨
       ((stage U.k).φ ((U.i : ℝ), t) ∈ V.end1 ∧ (stage U.k).φ ((U.j : ℝ) + 1, t) ∈ V.end0)) := by sorry
