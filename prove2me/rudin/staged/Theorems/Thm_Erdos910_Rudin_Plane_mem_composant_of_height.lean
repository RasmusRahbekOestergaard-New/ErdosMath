import Mathlib
import Definitions.Def_Rudin_Continuum_L3Tools

open Set Metric Topology
open Erdos910
open Erdos910.Rudin
open Erdos910.Rudin.Plane
open Erdos910.Rudin.Chains
open Erdos910.Rudin.RudinSeq(Section)

theorem Erdos910.Rudin.Plane.mem_composant_of_height (U : Section Q) {x x' y : ℝ}
    (hx : x ∈ Icc (U.i : ℝ) (U.j + 1)) (hx' : x' ∈ Icc (U.i : ℝ) (U.j + 1))
    (hy : y ∈ heights U) :
    (stage U.k).φ (x', y) ∈ composant Q.I ((stage U.k).φ (x, y)) := by sorry
