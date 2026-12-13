import Mathlib
import Definitions.Def_Rudin_Continuum_Product

open Set Metric Topology
open Erdos910
open Erdos910.Rudin
open Erdos910.Rudin.Plane
open Erdos910.Rudin.Chains
open Erdos910.Rudin.RudinSeq(Section)

theorem Erdos910.Rudin.Plane.closure_diff_carrier (U : Section Q) : closure U.carrier \ U.carrier = U.ends := by sorry
