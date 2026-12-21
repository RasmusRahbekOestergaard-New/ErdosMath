import Mathlib
import Definitions.Def_Sieve_SelbergBounds_defs
import Theorems.Thm_SelbergSieve_selberg_bound_simple
import Definitions.Def_E5_Covering
import Definitions.Def_E5_Defs
import Definitions.Def_E5_TwinSieve

open Finset Filter Real
open scoped Topology
open Erdos5

theorem Erdos5.eventually_sqrt_mul_log_sq_le (K : ℝ) :
    ∀ᶠ x : ℕ in atTop, K * √(x : ℝ) * log x ^ 2 ≤ x := by sorry
