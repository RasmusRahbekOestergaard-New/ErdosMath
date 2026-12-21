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
theorem solution (x g : ℕ) :
    #{n ∈ range (Nat.count Nat.Prime x - 1) | primeGap n = g} ≤
      #{n ∈ range x | n.Prime ∧ (n + g).Prime} := by
  have hinf := Nat.infinite_setOfPred_prime
  refine card_le_card_of_injOn (Nat.nth Nat.Prime) ?_ ?_
  · intro n hn
    simp only [coe_filter, mem_range, Set.mem_ofPred_eq] at hn ⊢
    have hlt : Nat.nth Nat.Prime n < x := Nat.nth_lt_of_lt_count (by omega)
    have hmono : Nat.nth Nat.Prime n < Nat.nth Nat.Prime (n + 1) :=
      Nat.nth_strictMono hinf (Nat.lt_succ_self n)
    refine ⟨hlt, Nat.prime_nth_prime n, ?_⟩
    have : Nat.nth Nat.Prime n + g = Nat.nth Nat.Prime (n + 1) := by
      have := hn.2; unfold primeGap at this; omega
    rw [this]
    exact Nat.prime_nth_prime _
  · exact fun a _ b _ h => (Nat.nth_strictMono hinf).injective h
