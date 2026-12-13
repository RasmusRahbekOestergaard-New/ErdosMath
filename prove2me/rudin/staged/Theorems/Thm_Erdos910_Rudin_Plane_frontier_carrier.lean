import Mathlib
import Definitions.Def_Rudin_Continuum_Product

open Set Metric Topology Fin.CommRing
open Erdos910
open Erdos910.Rudin
open Erdos910.Rudin.Plane
open Erdos910.Rudin.Chains
open Erdos910.Rudin.RudinSeq(Section)
variable (U : Section Q)

theorem Erdos910.Rudin.Plane.frontier_carrier {p : E} : p ∈ closure U.carrier \ U.carrier ↔
    ∃ x y : ℝ, (x = U.i ∨ x = U.j + 1) ∧ y ∈ heights U ∧ p = (stage U.k).φ (x, y) := by sorry
