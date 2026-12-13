import Mathlib
import Definitions.Def_Rudin_Continuum_Boxes

open Set Metric Topology
open Erdos910
open Erdos910.Rudin
open Erdos910.Rudin.Plane
open Erdos910.Rudin.Chains
open Erdos910.Rudin.RudinSeq(Section)
open Erdos910.Rudin.Plane.Box
variable (U : Section Q) (β : Box)
variable {U β}

theorem Erdos910.Rudin.Plane.Box.Ok.reg_eq (h : β.Ok U) : ∃ O, IsOpen O ∧ β.reg U = Q.I ∩ O := by sorry
