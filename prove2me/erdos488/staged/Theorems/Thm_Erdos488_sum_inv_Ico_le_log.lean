import Mathlib
import Definitions.Def_E488_Analytic

open Finset Real
open scoped Classical
open Erdos488

theorem Erdos488.sum_inv_Ico_le_log {a b : ℕ} (ha : 2 ≤ a) (hab : a ≤ b) :
    ∑ T ∈ Ico a b, (1 / (T : ℝ)) ≤ log ((b : ℝ) - 1) - log ((a : ℝ) - 1) := by sorry
