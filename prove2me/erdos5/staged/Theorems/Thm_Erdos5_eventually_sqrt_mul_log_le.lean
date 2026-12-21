import Mathlib
import Definitions.Def_E5_Covering
import Definitions.Def_E5_Defs

open Finset Filter Real
open scoped Topology
open Erdos5

theorem Erdos5.eventually_sqrt_mul_log_le (K : ℝ) :
    ∀ᶠ y : ℕ in atTop, K * √(y : ℝ) * log y ≤ y := by sorry
