import Mathlib
import Definitions.Def_E5_Covering
import Definitions.Def_E5_Defs

open Finset Filter Real
open scoped Topology
open Erdos5
theorem solution (N U : ℕ) (hN : 2 ≤ N) (h : ∀ m ∈ Icc 1 U, ¬ (N + m).Prime) :
    ∃ n, n + 1 = Nat.primeCounting N ∧ n ≤ N ∧ U < primeGap n := by
  have hinf := Nat.infinite_setOfPred_prime
  have hk : 0 < Nat.count Nat.Prime (N + 1) := by
    rw [Nat.lt_nth_iff_count_lt hinf, Nat.nth_prime_zero_eq_two]; omega
  obtain ⟨n, hn⟩ : ∃ n, n + 1 = Nat.count Nat.Prime (N + 1) := ⟨_, Nat.sub_add_cancel hk⟩
  have h1 : Nat.nth Nat.Prime n < N + 1 := Nat.nth_lt_of_lt_count (by omega)
  have h2 : N + U < Nat.nth Nat.Prime (n + 1) := by
    by_contra hcon
    push Not at hcon
    have hprime : (Nat.nth Nat.Prime (n + 1)).Prime := Nat.prime_nth_prime _
    by_cases hle : Nat.nth Nat.Prime (n + 1) < N + 1
    · have hlt : n + 1 < Nat.count Nat.Prime (N + 1) := (Nat.lt_nth_iff_count_lt hinf).2 hle
      omega
    · refine h (Nat.nth Nat.Prime (n + 1) - N) (mem_Icc.2 ⟨by omega, by omega⟩) ?_
      rwa [Nat.add_sub_cancel' (by omega)]
  refine ⟨n, hn, ?_, ?_⟩
  · have hid : n ≤ Nat.nth Nat.Prime n := (Nat.nth_strictMono hinf).id_le n
    omega
  · unfold primeGap
    omega
