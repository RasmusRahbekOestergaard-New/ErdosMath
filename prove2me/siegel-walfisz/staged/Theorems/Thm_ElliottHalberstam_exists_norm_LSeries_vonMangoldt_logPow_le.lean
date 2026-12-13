import Mathlib
import Definitions.Def_EH_LFunctionLowerBounds

open Finset LSeries Filter Topology
open scoped ArithmeticFunction.vonMangoldt
open ElliottHalberstam

theorem ElliottHalberstam.exists_norm_LSeries_vonMangoldt_logPow_le (k : ℕ) :
    ∃ c ≥ (1 : ℝ), ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (s : ℂ), 1 < s.re →
      ∀ P δ : ℝ, 1 ≤ P → 0 < δ → δ ≤ 1 → δ ≤ ‖LSeries (fun n : ℕ ↦ χ n) s‖ →
      (∀ j ≤ k + 1,
        ‖LSeries (fun n ↦ χ (n : ZMod q) * ((Real.log n : ℝ) : ℂ) ^ j) s‖ ≤ P ^ (j + 1)) →
      ‖LSeries (fun n ↦ χ (n : ZMod q) * (Λ n : ℂ) * ((Real.log n : ℝ) : ℂ) ^ k) s‖
        ≤ c * (P ^ 2 / δ) ^ (k + 1) := by sorry
