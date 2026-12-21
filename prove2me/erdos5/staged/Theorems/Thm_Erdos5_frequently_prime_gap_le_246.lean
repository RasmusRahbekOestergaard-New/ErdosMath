import Mathlib
import Theorems.Thm_BoundedPrimeGap_bounded_prime_gap_246_v2
import Definitions.Def_E5_Defs

open Filter Real
open scoped Topology
open Erdos5

theorem Erdos5.frequently_prime_gap_le_246 :
    ∃ᶠ m in Filter.atTop, Nat.nth Nat.Prime (m + 1) - Nat.nth Nat.Prime m ≤ 246 := by sorry
