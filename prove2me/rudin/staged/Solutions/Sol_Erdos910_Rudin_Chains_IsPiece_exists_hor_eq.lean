import Mathlib
import Definitions.Def_Rudin_Continuum_Chart

open Set Metric Topology
open Erdos910
open Erdos910.Rudin
open Erdos910.Rudin.Chains
variable {E : Type} [MetricSpace E] (S₀ : Stage E)
open Erdos910.Rudin.Chains.Piece
variable {S₀}
theorem solution {s d a b : ℕ} {pc : Piece} (h : IsPiece S₀ s d a b pc) {x₀ : ℝ}
    (hx₀ : x₀ ∈ Ioo (a : ℝ) b) : ∃ x ∈ Ioo (pc.c : ℝ) pc.e, pc.hor x = x₀ := by
  have hP := h.P_pos
  have := h.ends
  simp only [Piece.hor_eq] at this ⊢
  rcases this with ⟨hs, ha, hb⟩ | ⟨hs, ha, hb⟩ <;> rw [hs] at ha hb ⊢
  · refine ⟨(x₀ - pc.α) * pc.P, ⟨?_, ?_⟩, by field_simp; ring⟩
    · rw [← div_lt_div_iff_of_pos_right hP, mul_div_assoc, div_self hP.ne', mul_one]
      linarith [hx₀.1]
    · rw [← div_lt_div_iff_of_pos_right hP, mul_div_assoc, div_self hP.ne', mul_one]
      linarith [hx₀.2]
  · refine ⟨(pc.α - x₀) * pc.P, ⟨?_, ?_⟩, by field_simp; ring⟩
    · rw [← div_lt_div_iff_of_pos_right hP, mul_div_assoc, div_self hP.ne', mul_one]
      linarith [hx₀.2]
    · rw [← div_lt_div_iff_of_pos_right hP, mul_div_assoc, div_self hP.ne', mul_one]
      linarith [hx₀.1]
