import Mathlib
import Definitions.Def_EH_DirichletSeriesBounds

open Finset
open ElliottHalberstam

theorem ElliottHalberstam.exists_pow_log_le_sqrt (j : ℕ) :
    ∃ K ≥ (1 : ℝ), ∀ x : ℝ, 1 ≤ x → (2 + Real.log x) ^ j ≤ K * √x := by sorry
