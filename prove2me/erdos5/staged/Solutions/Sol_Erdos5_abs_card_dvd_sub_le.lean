import Mathlib
import Theorems.Thm_Erdos5_abs_card_sub_le

open Finset
open Erdos5
open Classical
theorem solution (d x m : ℕ) (hm : Squarefree m) :
    |((#{n ∈ range x | m ∣ n * (n + d)} : ℕ) : ℝ) -
        2 ^ #{p ∈ m.primeFactors | ¬ p ∣ d} * x / m| ≤ 2 ^ #{p ∈ m.primeFactors | ¬ p ∣ d} := by
  have h := abs_card_sub_le d x m.primeFactors (fun p hp => Nat.prime_of_mem_primeFactors hp)
    1 0 one_pos (fun p _ => Nat.coprime_one_left p)
  have hset : {n ∈ range x | n ≡ 0 [MOD 1] ∧ ∀ p ∈ m.primeFactors, p ∣ n * (n + d)} =
      {n ∈ range x | m ∣ n * (n + d)} := by
    ext n
    simp only [mem_filter, Nat.modEq_one, true_and]
    refine and_congr_right fun _ => ⟨fun h => ?_, fun h p hp => (Nat.dvd_of_mem_primeFactors hp).trans h⟩
    rw [← Nat.prod_primeFactors_of_squarefree hm]
    exact Finset.prod_primes_dvd _ (fun p hp => (Nat.prime_of_mem_primeFactors hp).prime) h
  have hprod : ((1 : ℕ) : ℝ) * ((∏ p ∈ m.primeFactors, p : ℕ) : ℝ) = m := by
    rw [Nat.cast_one, one_mul, Nat.prod_primeFactors_of_squarefree hm]
  rw [hset, hprod] at h
  exact h
