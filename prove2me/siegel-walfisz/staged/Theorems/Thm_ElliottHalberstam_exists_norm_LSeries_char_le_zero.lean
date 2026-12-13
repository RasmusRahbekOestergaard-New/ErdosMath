import Mathlib
import Definitions.Def_EH_LFunctionLowerBounds

open Finset Filter Topology
open ElliottHalberstam
variable {q : ℕ} [NeZero q]

theorem ElliottHalberstam.exists_norm_LSeries_char_le_zero :
    ∃ C ≥ (1 : ℝ), ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q), χ ≠ 1 →
      ∀ s : ℂ, 1 ≤ s.re →
      ‖LSeries (fun n : ℕ ↦ χ n) s‖ ≤ C * (1 + Real.log (q * ‖s‖)) := by sorry
