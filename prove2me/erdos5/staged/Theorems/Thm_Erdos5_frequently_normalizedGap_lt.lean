import Mathlib
import Theorems.Thm_BoundedPrimeGap_bounded_prime_gap_246_v2
import Definitions.Def_E5_Defs

open Filter Real
open scoped Topology
open Erdos5

theorem Erdos5.frequently_normalizedGap_lt {ε : ℝ} (hε : 0 < ε) :
    ∃ᶠ n in atTop, normalizedGap n < ε := by sorry
