import Mathlib
import Definitions.Def_Rudin_Construction

open Set Metric Topology Cardinal Ordinal Order
open Erdos910
open Erdos910.Rudin
open Erdos910.Rudin.RudinContinuum
variable {E : Type} [MetricSpace E] (R : RudinContinuum E)

theorem Erdos910.Rudin.RudinContinuum.exists_enum [TopologicalSpace.SeparableSpace E] (hE : #E ≤ 𝔠) (hCH : (ℵ₁ : Cardinal.{0}) = 𝔠) :
    ∃ g : Ordinal.{0} → R.Tgt, ∀ t, ∃ α < ω₁, g α = t := by sorry
