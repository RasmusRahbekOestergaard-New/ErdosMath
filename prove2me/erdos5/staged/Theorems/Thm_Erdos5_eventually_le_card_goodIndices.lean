import Mathlib
import Definitions.Def_Sieve_SelbergBounds_defs
import Theorems.Thm_SelbergSieve_selberg_bound_simple
import Definitions.Def_E5_DistinctGaps

open Finset Filter Real
open scoped Topology
open Erdos5

theorem Erdos5.eventually_le_card_goodIndices :
    ∀ᶠ x : ℕ in atTop, (x : ℝ) / (8 * log x) ≤ #(goodIndices x) := by sorry
