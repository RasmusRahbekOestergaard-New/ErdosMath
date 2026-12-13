import Mathlib
import Definitions.Def_Rudin_Continuum_Strips

open Set Metric Topology
open Erdos910
open Erdos910.Rudin
open Erdos910.Rudin.Plane
open Erdos910.Rudin.Chains
open Erdos910.Rudin.RudinSeq(Section)

theorem Erdos910.Rudin.Plane.mem_closure_arc (W : Section Q) {x y : ℝ} (hx : x ∈ Icc (W.i : ℝ) (W.j + 1))
    (hy : y ∈ Icc (0 : ℝ) 1) : (stage W.k).φ (x, y) ∈ closure (arc W y) := by sorry
