import Mathlib
import Definitions.Def_Rudin_Continuum_Chart

open Set Metric Topology
open Erdos910
open Erdos910.Rudin
open Erdos910.Rudin.Chains
variable {E : Type} [MetricSpace E] (S₀ : Stage E)
open Erdos910.Rudin.Chains.Piece
variable {S₀}

theorem Erdos910.Rudin.Chains.IsPiece.exists_hor_eq {s d a b : ℕ} {pc : Piece} (h : IsPiece S₀ s d a b pc) {x₀ : ℝ}
    (hx₀ : x₀ ∈ Ioo (a : ℝ) b) : ∃ x ∈ Ioo (pc.c : ℝ) pc.e, pc.hor x = x₀ := by sorry
