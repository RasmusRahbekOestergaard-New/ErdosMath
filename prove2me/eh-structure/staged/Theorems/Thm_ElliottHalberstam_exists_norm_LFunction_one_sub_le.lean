import Mathlib
import Definitions.Def_EH_LFunctionLowerBounds

open Finset Filter Topology
open ElliottHalberstam
variable {q : ℕ} [NeZero q]

theorem ElliottHalberstam.exists_norm_LFunction_one_sub_le :
    ∃ C ≥ (1 : ℝ), ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q), χ ≠ 1 →
      ∀ s : ℂ, 1 < s.re → s.re ≤ 2 → |s.im| ≤ 1 →
      ‖LSeries (fun n : ℕ ↦ χ n) s - DirichletCharacter.LFunction χ 1‖
        ≤ C * ‖s - 1‖ * (1 + Real.log q) ^ 2 := by sorry
