import Mathlib
import Definitions.Def_Rudin_Interface

open Set Metric Topology
open Erdos910
open Erdos910.Rudin
variable {E : Type} [MetricSpace E]
open Erdos910.Rudin.RudinContinuum
variable (R : RudinContinuum E)
variable {R}

theorem Erdos910.Rudin.RudinContinuum.exists_good {s : St E} (hs : R.Inv s) (t : R.Tgt) :
    ∃ s', R.Inv s' ∧ Mono s s' ∧ R.Handled t s s' := by sorry
