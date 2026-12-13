import Mathlib
import Definitions.Def_Rudin_Continuum_Product

open Set Metric Topology Fin.CommRing
open Erdos910
open Erdos910.Rudin
open Erdos910.Rudin.Plane
open Erdos910.Rudin.Chains
open Erdos910.Rudin.RudinSeq(Section)

theorem Erdos910.Rudin.Plane.Section.inRun (U : Section Q) {x x' : ℝ} (hx : x ∈ Icc (U.i : ℝ) (U.j + 1))
    (hx' : x' ∈ Icc (U.i : ℝ) (U.j + 1)) :
    InRun (stages (base planeHomeomorph) (U.k + 1)).L (stages (base planeHomeomorph) (U.k + 1)).m
      x x' := by sorry
