import Mathlib
import Definitions.Def_EH_DirichletSeriesBounds

open Finset
open ElliottHalberstam
variable {q : ℕ} [NeZero q]

theorem ElliottHalberstam.exists_norm_LSeries_periodic_le (j : ℕ) :
    ∃ C > (0 : ℝ), ∀ (q : ℕ) [NeZero q] (f : ZMod q → ℂ), ∑ i, f i = 0 → (∀ i, ‖f i‖ ≤ 1) →
      ∀ s : ℂ, 1 ≤ s.re →
      ‖LSeries (fun n ↦ f (n : ZMod q) * ((Real.log n : ℝ) : ℂ) ^ j) s‖
        ≤ C * (1 + Real.log (q * (j + ‖s‖))) ^ (j + 1) := by sorry
