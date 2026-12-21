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

theorem Erdos5.card_prime_pairs_le_explicit (x g : ℕ) (hx : 2 ^ 64 ≤ x) (hg : 1 ≤ g) :
    ((#{n ∈ range x | n.Prime ∧ (n + g).Prime} : ℕ) : ℝ) ≤
      1 + 2 * √(x : ℝ) +
        4096 * (∏ p ∈ g.primeFactors, (1 - 1 / (p : ℝ))⁻¹) * (x / log x ^ 2) := by sorry
