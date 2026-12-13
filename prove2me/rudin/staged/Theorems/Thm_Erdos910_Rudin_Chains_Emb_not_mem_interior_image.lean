import Mathlib
import Definitions.Def_Rudin_Continuum_Product

open Set Metric Topology Fin.CommRing
open Erdos910
open Erdos910.Rudin
open Erdos910.Rudin.Chains
variable {E : Type} [MetricSpace E]

theorem Erdos910.Rudin.Chains.Emb.not_mem_interior_image {L : ℕ} {φ : ℝ × ℝ → E} (h : Emb L φ) {A : Set (ℝ × ℝ)}
    (hA : A ⊆ rect L) {p : ℝ × ℝ} (hp : p ∈ rect L)
    (hq : ∀ ε > 0, ∃ q ∈ rect L, q ∉ A ∧ dist q p < ε) : φ p ∉ interior (φ '' A) := by sorry
