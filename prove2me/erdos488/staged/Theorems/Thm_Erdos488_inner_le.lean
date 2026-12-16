import Mathlib
import Definitions.Def_E488_Analytic

open Finset Real
open scoped Classical
open Erdos488

theorem Erdos488.inner_le {u : ℕ} (hu : 66001 ≤ u) (s : Finset ℕ) :
    ∑ T ∈ s, (if T < u ∧ u + 1 ≤ 67 * T then 1 / (T : ℝ) else 0) ≤ 4.25 := by sorry
