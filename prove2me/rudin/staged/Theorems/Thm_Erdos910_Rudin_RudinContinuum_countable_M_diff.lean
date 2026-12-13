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
variable (R)
variable {R}
variable {g}

theorem Erdos910.Rudin.RudinContinuum.countable_M_diff [TopologicalSpace.SeparableSpace E]
    (hg : ∀ t, ∃ α < ω₁, g α = t) {N : Set E} (hNM : N ⊆ R.M g) (hN : IsConnected N)
    (hNt : N.Nontrivial) : (R.M g \ N).Countable := by sorry
