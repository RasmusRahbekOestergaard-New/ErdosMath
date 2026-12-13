import Mathlib
import Definitions.Def_EH_LFunctionLowerBounds

open Finset LSeries Filter Topology
open scoped ArithmeticFunction.vonMangoldt
open ElliottHalberstam

theorem ElliottHalberstam.exists_norm_LSeries_vonMangoldt_le_of_siegel (hS : SiegelStatement) (k : ℕ) {ε : ℝ}
    (hε : 0 < ε) :
    ∃ M > (0 : ℝ), ∃ c > (0 : ℝ), ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q), χ ≠ 1 →
      ∀ s : ℂ, 1 < s.re → s.re ≤ 2 → s.re - 1 ≤ c * (q : ℝ) ^ (-ε) →
      ‖LSeries (fun n ↦ χ (n : ZMod q) * (Λ n : ℂ) * ((Real.log n : ℝ) : ℂ) ^ k) s‖
        ≤ M * ((1 + Real.log (q * ((k + 1 : ℕ) + ‖s‖))) ^ 3 * (s.re - 1) ^ (-(3 / 4 : ℝ))
          * (q : ℝ) ^ ε) ^ (k + 1) := by sorry
