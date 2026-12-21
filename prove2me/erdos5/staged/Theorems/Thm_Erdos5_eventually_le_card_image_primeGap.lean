import Mathlib
import Definitions.Def_Sieve_SelbergBounds_defs
import Theorems.Thm_SelbergSieve_selberg_bound_simple
import Definitions.Def_E5_DistinctGaps

open Finset Filter Real
open scoped Topology
open Erdos5

theorem Erdos5.eventually_le_card_image_primeGap :
    ∀ᶠ x : ℕ in atTop,
      1 / (32 * 1769472 ^ 2) * log (x : ℝ) ≤ #((goodIndices x).image primeGap) := by sorry
