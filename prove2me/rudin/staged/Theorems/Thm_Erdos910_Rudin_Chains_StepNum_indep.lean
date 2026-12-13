import Mathlib
import Definitions.Def_Rudin_Continuum_Product

open Set Metric Topology Fin.CommRing
open Erdos910
open Erdos910.Rudin
open Erdos910.Rudin.Chains
variable {N u k L m L' m' : ℕ} (hn : StepNum N u k L m L' m')
include hn

theorem Erdos910.Rudin.Chains.StepNum.indep {A : Set (ℝ × ℝ)} (hA : A ⊆ rect L')
    (hind : ∀ x x' y, InRun L' m' x x' → (x, y) ∈ A → (x', y) ∈ A) {x x' y : ℝ}
    (hxx : InRun L m x x') (h : (x, y) ∈ stepMap N u k '' A) : (x', y) ∈ stepMap N u k '' A := by sorry
