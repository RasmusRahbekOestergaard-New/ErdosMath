import Mathlib
import Definitions.Def_Rudin_Continuum_Product

open Set Metric Topology Fin.CommRing
open Erdos910
open Erdos910.Rudin
open Erdos910.Rudin.Chains
variable {E : Type} [MetricSpace E] (S₀ : Stage E)

theorem Erdos910.Rudin.Chains.approx_indep (d : ℕ) : ∀ s x x' y, InRun (stages S₀ s).L (stages S₀ s).m x x' →
    (x, y) ∈ approx S₀ s d → (x', y) ∈ approx S₀ s d := by sorry
