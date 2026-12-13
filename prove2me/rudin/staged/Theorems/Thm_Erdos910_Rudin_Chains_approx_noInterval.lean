import Mathlib
import Definitions.Def_Rudin_Continuum_Product

open Set Metric Topology Fin.CommRing
open Erdos910
open Erdos910.Rudin
open Erdos910.Rudin.Chains
variable {E : Type} [MetricSpace E] (S₀ : Stage E)

theorem Erdos910.Rudin.Chains.approx_noInterval (d : ℕ) : ∀ s x y₁ y₂, Good (stages S₀ s).L (stages S₀ s).m x →
    (∀ y ∈ Icc y₁ y₂, (x, y) ∈ approx S₀ s d) → y₂ - y₁ ≤ (1 / 6 : ℝ) ^ d := by sorry
