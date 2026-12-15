import Mathlib
import Definitions.Def_EH_LFunctionLowerBounds

open Finset Filter Topology
open ElliottHalberstam
variable {q : ℕ} [NeZero q]

theorem ElliottHalberstam.exists_le_norm_LSeries_of_siegel (hS : SiegelStatement) {ε : ℝ} (hε : 0 < ε) :
    ∃ c > (0 : ℝ), ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q), χ ≠ 1 →
      ∀ s : ℂ, 1 < s.re → s.re ≤ 2 → s.re - 1 ≤ c * (q : ℝ) ^ (-ε) →
      c * (s.re - 1) ^ (3 / 4 : ℝ) * (q : ℝ) ^ (-ε) / (1 + Real.log (q * ‖s‖))
        ≤ ‖LSeries (fun n : ℕ ↦ χ n) s‖ := by sorry
