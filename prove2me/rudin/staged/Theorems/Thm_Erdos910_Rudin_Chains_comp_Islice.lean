import Mathlib
import Definitions.Def_Rudin_Continuum_Chart

open Set Metric Topology
open Erdos910
open Erdos910.Rudin
open Erdos910.Rudin.Chains
variable {E : Type} [MetricSpace E] (S₀ : Stage E)

theorem Erdos910.Rudin.Chains.comp_Islice (s d : ℕ) : comp S₀ s d '' Islice S₀ (s + d) = Islice S₀ s := by sorry
