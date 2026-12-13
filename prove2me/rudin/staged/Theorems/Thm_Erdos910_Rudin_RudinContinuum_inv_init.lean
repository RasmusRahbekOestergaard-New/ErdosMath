import Mathlib
import Definitions.Def_Rudin_Interface

open Set Metric Topology
open Erdos910
open Erdos910.Rudin
variable {E : Type} [MetricSpace E]
open Erdos910.Rudin.RudinContinuum
variable (R : RudinContinuum E)

theorem Erdos910.Rudin.RudinContinuum.inv_init : R.Inv R.init := by sorry
