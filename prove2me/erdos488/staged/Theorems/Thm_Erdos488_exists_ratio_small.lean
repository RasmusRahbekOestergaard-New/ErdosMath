import Mathlib
import Definitions.Def_E488_Smooth

open Finset Filter Topology
open scoped Classical
open Erdos488

theorem Erdos488.exists_ratio_small (j₀ : ℕ) :
    ∃ j ≥ j₀, (Psi (67 ^ (j + 1)) : ℝ) ≤ 1.01 * Psi (67 ^ j) := by sorry
