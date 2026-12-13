import Mathlib
import Definitions.Def_Rudin_Construction

open Set Metric Topology Cardinal Ordinal Order
open Erdos910
open Erdos910.Rudin
open Erdos910.Rudin.RudinContinuum
variable {E : Type} [MetricSpace E] (R : RudinContinuum E)
variable {R}
variable (R)
variable {R} (g : Ordinal.{0} → R.Tgt)

theorem Erdos910.Rudin.RudinContinuum.stage_inv : ∀ β < ω₁, R.Inv (R.stage g β) ∧ ∀ α ≤ β, Mono (R.stage g α) (R.stage g β) := by sorry
