import Mathlib
import Definitions.Def_Sieve_SelbergBounds_defs
import Theorems.Thm_SelbergSieve_selberg_bound_simple
import Definitions.Def_E5_TwinSieve

open Finset
open scoped ArithmeticFunction.omega
open Erdos5
variable (d x Y : ℕ) (hd : Even d) (hY : 1 ≤ Y)
open Classical

theorem Erdos5.sum_nu_ge (hd0 : d ≠ 0) (V W : ℕ) (hVW : V * V ≤ W) :
    (∑ a ∈ Icc 1 V, 1 / (a : ℝ)) ^ 2 * ∏ p ∈ d.primeFactors, (1 - 1 / (p : ℝ)) ≤
      ∑ m ∈ Icc 1 W, nu d m := by sorry
