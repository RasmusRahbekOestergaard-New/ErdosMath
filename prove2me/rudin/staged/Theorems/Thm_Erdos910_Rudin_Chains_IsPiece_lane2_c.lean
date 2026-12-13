import Mathlib
import Definitions.Def_Rudin_Continuum_Chart

open Set Metric Topology
open Erdos910
open Erdos910.Rudin
open Erdos910.Rudin.Chains
variable {E : Type} [MetricSpace E] (S₀ : Stage E)
open Erdos910.Rudin.Chains.Piece
variable {S₀}

theorem Erdos910.Rudin.Chains.IsPiece.lane2_c {s d a b : ℕ} {pc : Piece} (h : IsPiece S₀ s d a b pc) :
    (stages S₀ (s + d + 1)).m + 1 ≤
      (lane2 (numN S₀ (s + d)) (numU S₀ (s + d)) (numK S₀ (s + d)) pc).c := by sorry
