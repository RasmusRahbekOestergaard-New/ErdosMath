import Mathlib
import Definitions.Def_Rudin_Continuum_Product

open Set Metric Topology Fin.CommRing
open Erdos910
open Erdos910.Rudin
open Erdos910.Rudin.Chains
variable {N u k L m L' m' : ℕ} (hn : StepNum N u k L m L' m')
include hn

theorem Erdos910.Rudin.Chains.StepNum.noInterval {A : Set (ℝ × ℝ)} (hA : A ⊆ rect L') {δ : ℝ} (hδ : 0 ≤ δ)
    (hind : ∀ x y₁ y₂, Good L' m' x → (∀ y ∈ Icc y₁ y₂, (x, y) ∈ A) → y₂ - y₁ ≤ δ)
    {x y₁ y₂ : ℝ} (hx : Good L m x) (h : ∀ y ∈ Icc y₁ y₂, (x, y) ∈ stepMap N u k '' A) :
    y₂ - y₁ ≤ δ / N := by sorry
