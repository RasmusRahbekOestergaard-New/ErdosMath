import Mathlib
import Definitions.Def_Rudin_Continuum_Chart

open Set Metric Topology
open Erdos910
open Erdos910.Rudin
open Erdos910.Rudin.Chains
variable {E : Type} [MetricSpace E] (S₀ : Stage E)
open Erdos910.Rudin.Chains.Piece
variable {S₀}
theorem solution {s d a b : ℕ} {pc : Piece} (h : IsPiece S₀ s d a b pc) :
    (stages S₀ (s + d + 1)).m + 1 ≤
      (lane2 (numN S₀ (s + d)) (numU S₀ (s + d)) (numK S₀ (s + d)) pc).c := by
  have hn := (nums_spec S₀ (s + d)).1
  have hrun0 := h.run
  have hmL : (stages S₀ (s + d)).m + 2 ≤ (stages S₀ (s + d)).L := (stages S₀ (s + d)).lt
  have hm' : (stages S₀ (s + d + 1)).m = numK S₀ (s + d) := hn.hm'
  rw [hm']
  simp only [lane2]
  generalize numN S₀ (s + d) = N at hn
  generalize numU S₀ (s + d) = u at hn
  generalize numK S₀ (s + d) = k at hn
  generalize (stages S₀ (s + d)).L = L at hn hrun0 hmL
  generalize (stages S₀ (s + d)).m = m at hn hrun0 hmL
  obtain ⟨hu, hk⟩ := hn.nat
  have he1 : pc.e + 1 ≤ L := hrun0.e_lt hmL
  have m3 := Nat.mul_le_mul_right N he1
  simp only [Nat.succ_mul] at m3
  omega
