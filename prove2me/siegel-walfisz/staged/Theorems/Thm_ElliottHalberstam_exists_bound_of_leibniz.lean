import Mathlib
import Definitions.Def_EH_LFunctionLowerBounds

open Finset LSeries Filter Topology
open scoped ArithmeticFunction.vonMangoldt
open ElliottHalberstam

theorem ElliottHalberstam.exists_bound_of_leibniz (k : ℕ) :
    ∃ c ≥ (1 : ℝ), ∀ (A W : ℕ → ℂ) (P δ : ℝ), 1 ≤ P → 0 < δ → δ ≤ 1 → δ ≤ ‖W 0‖ →
      (∀ j ≤ k + 1, ‖W j‖ ≤ P ^ (j + 1)) →
      (∀ m ≤ k, W (m + 1)
        = ∑ ij ∈ antidiagonal m, (m.choose ij.1 : ℂ) * (A ij.1 * W ij.2)) →
      ‖A k‖ ≤ c * (P ^ 2 / δ) ^ (k + 1) := by sorry
