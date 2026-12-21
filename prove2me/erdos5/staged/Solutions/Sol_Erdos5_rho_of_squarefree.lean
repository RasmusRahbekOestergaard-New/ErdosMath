import Mathlib
import Definitions.Def_E5_Rho

open Finset
open Erdos5
open Classical
theorem solution (d : ℕ) {m : ℕ} (hm : Squarefree m) :
    rho d m = 2 ^ #{p ∈ m.primeFactors | ¬ p ∣ d} := by
  unfold rho
  rw [Finsupp.prod, Nat.support_factorization]
  have h1 : ∀ p ∈ m.primeFactors, (if p ∣ d then (1 : ℝ) else 2) ^ m.factorization p =
      if ¬ p ∣ d then 2 else 1 := by
    intro p hp
    have hle : m.factorization p ≤ 1 := hm.natFactorization_le_one p
    have hpos : 0 < m.factorization p :=
      (Nat.prime_of_mem_primeFactors hp).factorization_pos_of_dvd hm.ne_zero
        (Nat.dvd_of_mem_primeFactors hp)
    have : m.factorization p = 1 := by omega
    rw [this, pow_one]
    split_ifs <;> rfl
  rw [prod_congr rfl h1, prod_ite, prod_const_one, mul_one, prod_const]
