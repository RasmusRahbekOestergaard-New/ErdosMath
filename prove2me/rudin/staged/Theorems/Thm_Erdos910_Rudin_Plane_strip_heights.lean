import Mathlib
import Definitions.Def_Rudin_Continuum_Strips

open Set Metric Topology
open Erdos910
open Erdos910.Rudin
open Erdos910.Rudin.Plane
open Erdos910.Rudin.Chains
open Erdos910.Rudin.RudinSeq(Section)

theorem Erdos910.Rudin.Plane.strip_heights {U V : Section Q} (hV : V.IsStrip U) :
    ∃ K : Set ℝ, IsClosed K ∧ K ⊆ heights U ∧
      V.carrier = (stage U.k).φ '' (Ioo (U.i : ℝ) (U.j + 1) ×ˢ K) := by sorry
