import Mathlib
import Definitions.Def_EH_LFunctionLowerBounds

open Finset Filter Topology
open ElliottHalberstam
variable {q : ℕ} [NeZero q]

theorem ElliottHalberstam.exists_le_norm_LSeries_of_sq_ne_one :
    ∃ c > (0 : ℝ), ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q), χ ^ 2 ≠ 1 →
      ∀ s : ℂ, 1 < s.re → s.re ≤ 2 →
      c * (s.re - 1) ^ (3 / 4 : ℝ) / (1 + Real.log (q * ‖s‖))
        ≤ ‖LSeries (fun n : ℕ ↦ χ n) s‖ := by sorry
