import Mathlib
import Definitions.Def_Sieve_SelbergBounds_defs
import Theorems.Thm_SelbergSieve_selberg_bound_simple
import Definitions.Def_E5_Covering
import Definitions.Def_E5_Defs
import Definitions.Def_E5_TwinSieve

open Finset Filter Real
open scoped Topology
open Erdos5
open Classical

theorem Erdos5.card_prime_pairs_odd (x g : ℕ) (hg : Odd g) :
    #{n ∈ range x | n.Prime ∧ (n + g).Prime} ≤ 1 := by sorry
