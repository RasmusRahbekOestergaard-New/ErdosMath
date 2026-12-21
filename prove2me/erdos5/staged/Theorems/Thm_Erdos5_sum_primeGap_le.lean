import Mathlib
import Definitions.Def_Sieve_SelbergBounds_defs
import Theorems.Thm_SelbergSieve_selberg_bound_simple
import Definitions.Def_E5_Covering
import Definitions.Def_E5_Defs
import Definitions.Def_E5_TwinSieve

open Finset Filter Real
open scoped Topology
open Erdos5

theorem Erdos5.sum_primeGap_le (x : ℕ) :
    ∑ n ∈ range (Nat.count Nat.Prime x - 1), primeGap n ≤ x := by sorry
