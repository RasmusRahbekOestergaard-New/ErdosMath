import Mathlib
import Definitions.Def_Rudin_Construction
import Definitions.Def_Rudin_Continuum_BlockSec
import Theorems.Thm_Erdos910_Rudin_Plane_exists_block_strip

open Set Metric Topology
open Erdos910
open Erdos910.Rudin
open Erdos910.Rudin.Plane
open Erdos910.Rudin.Chains
open Erdos910.Rudin.RudinSeq(Section)
theorem solution (U : Section Q) {y₀ : ℝ} (hy₀ : y₀ ∈ heights U) {x₁ x₂ : ℝ}
    (h1 : (U.i : ℝ) < x₁) (h12 : x₁ < x₂) (h2 : x₂ < U.j + 1) {ε : ℝ} (hε : 0 < ε) :
    ∃ (W : Section Q) (u v : ℝ) (g : ℝ → ℝ),
      ((|u - x₁| < ε ∧ |v - x₂| < ε) ∨ (|u - x₂| < ε ∧ |v - x₁| < ε)) ∧
      Continuous g ∧ y₀ ∈ g '' heights W ∧ g '' heights W ⊆ heights U ∩ Ioo (y₀ - ε) (y₀ + ε) ∧
      (∀ K ⊆ heights W, (stage W.k).φ '' (Ioo (W.i : ℝ) (W.j + 1) ×ˢ K) =
        (stage U.k).φ '' (Ioo (min u v) (max u v) ×ˢ (g '' K))) ∧
      (∀ t ∈ heights W, (stage W.k).φ ((W.i : ℝ), t) = (stage U.k).φ (u, g t) ∧
        (stage W.k).φ ((W.j : ℝ) + 1, t) = (stage U.k).φ (v, g t)) := by
  obtain ⟨W, u, v, g, h1, h2, h3, h4, h5, h6, -⟩ := exists_block_strip U hy₀ h1 h12 h2 hε
  exact ⟨W, u, v, g, h1, h2, h3, h4, h5, h6⟩
