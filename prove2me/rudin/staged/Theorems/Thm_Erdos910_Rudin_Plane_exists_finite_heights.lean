import Mathlib
import Definitions.Def_Rudin_Continuum_Strips

open Set Metric Topology
open Erdos910
open Erdos910.Rudin
open Erdos910.Rudin.Plane
open Erdos910.Rudin.Chains
open Erdos910.Rudin.RudinSeq(Section)

theorem Erdos910.Rudin.Plane.exists_finite_heights (U W : Section Q) {y : ℝ} (hy : y ∈ heights W) :
    ∃ F : Finset ℝ, arc W y ∩ U.carrier ⊆
      (stage U.k).φ '' (Ioo (U.i : ℝ) (U.j + 1) ×ˢ (heights U ∩ (F : Set ℝ))) := by sorry
