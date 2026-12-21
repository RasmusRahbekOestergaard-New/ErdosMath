import Mathlib
import Definitions.Def_Sieve_SelbergBounds_defs
import Theorems.Thm_SelbergSieve_selberg_bound_simple
import Definitions.Def_E5_Covering
import Definitions.Def_E5_Defs
import Definitions.Def_E5_TwinSieve

open Finset Filter Real
open scoped Topology
open Erdos5
theorem solution (x : ℕ) :
    ∑ n ∈ range (Nat.count Nat.Prime x - 1), primeGap n ≤ x := by
  have hinf := Nat.infinite_setOfPred_prime
  have hmono : Monotone (Nat.nth Nat.Prime) := (Nat.nth_strictMono hinf).monotone
  unfold primeGap
  rw [sum_range_tsub hmono]
  rcases Nat.eq_zero_or_pos (Nat.count Nat.Prime x) with h | h
  · rw [h]; simp
  · have hlt : Nat.nth Nat.Prime (Nat.count Nat.Prime x - 1) < x :=
      Nat.nth_lt_of_lt_count (by omega)
    omega
