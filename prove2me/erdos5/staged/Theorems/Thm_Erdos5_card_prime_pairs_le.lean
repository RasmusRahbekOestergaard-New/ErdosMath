import Mathlib
import Definitions.Def_Sieve_SelbergBounds_defs
import Theorems.Thm_SelbergSieve_selberg_bound_simple
import Definitions.Def_E5_TwinSieve

open Finset
open scoped ArithmeticFunction.omega
open Erdos5
variable (d x Y : ℕ) (hd : Even d) (hY : 1 ≤ Y)
open Classical
include hd hY in

theorem Erdos5.card_prime_pairs_le (hd0 : d ≠ 0) (V : ℕ) (hV : 1 ≤ V) (hVY : (V * V) ^ 2 ≤ Y) :
    ((#{n ∈ range x | n.Prime ∧ (n + d).Prime} : ℕ) : ℝ) ≤
      Y + 1 + Y ^ 4 +
        x * (∏ p ∈ d.primeFactors, (1 - 1 / (p : ℝ))⁻¹) / (∑ a ∈ Icc 1 V, 1 / (a : ℝ)) ^ 2 := by sorry
