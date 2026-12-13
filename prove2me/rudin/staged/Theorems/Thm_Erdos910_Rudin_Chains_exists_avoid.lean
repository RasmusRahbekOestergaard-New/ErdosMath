import Mathlib
import Definitions.Def_Rudin_Continuum_Chart

open Set Metric Topology
open Erdos910
open Erdos910.Rudin
open Erdos910.Rudin.Chains
variable {E : Type} [MetricSpace E] (S₀ : Stage E)
open Erdos910.Rudin.Chains.Piece
variable {S₀}

theorem Erdos910.Rudin.Chains.exists_avoid {s a b : ℕ} (hab : RunI (stages S₀ s).L (stages S₀ s).m a b) (F : Finset ℝ) :
    ∀ d, ∀ pc ∈ pieces S₀ s a b d, ∃ D, ∃ pc' ∈ pieces S₀ s a b D,
      pc'.J ⊆ pc.J ∧ Disjoint pc'.J (F : Set ℝ) := by sorry
