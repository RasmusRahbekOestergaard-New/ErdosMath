import Mathlib
import Definitions.Def_Rudin_Continuum_Chart

open Set Metric Topology
open Erdos910
open Erdos910.Rudin
open Erdos910.Rudin.Chains
variable {E : Type} [MetricSpace E] (S₀ : Stage E)
open Erdos910.Rudin.Chains.Piece
variable {S₀}

theorem Erdos910.Rudin.Chains.exists_piece {s a b : ℕ} (hab : RunI (stages S₀ s).L (stages S₀ s).m a b) :
    ∀ d, ∀ p ∈ rect (stages S₀ (s + d)).L, (comp S₀ s d p).1 ∈ Icc (a : ℝ) b →
      ∃ pc ∈ pieces S₀ s a b d, p.1 ∈ Icc (pc.c : ℝ) pc.e := by sorry
