import Mathlib
import Definitions.Def_Sieve_SelbergBounds_defs
import Theorems.Thm_SelbergSieve_selberg_bound_simple
import Definitions.Def_E5_TwinSieve

open Finset
open scoped ArithmeticFunction.omega
open Erdos5
variable (d x Y : ℕ) (hd : Even d) (hY : 1 ≤ Y)
theorem solution {m : ℕ} (hm : Squarefree m) :
    (6 : ℝ) ^ #m.primeFactors ≤ (m : ℝ) ^ 3 := by
  have h2 : 2 ^ #m.primeFactors ≤ m := by
    calc 2 ^ #m.primeFactors = ∏ _p ∈ m.primeFactors, 2 := by rw [prod_const]
      _ ≤ ∏ p ∈ m.primeFactors, p :=
          prod_le_prod' fun p hp => (Nat.prime_of_mem_primeFactors hp).two_le
      _ = m := Nat.prod_primeFactors_of_squarefree hm
  have h2' : (2 : ℝ) ^ #m.primeFactors ≤ m := by exact_mod_cast h2
  calc (6 : ℝ) ^ #m.primeFactors ≤ 8 ^ #m.primeFactors :=
        pow_le_pow_left₀ (by norm_num) (by norm_num) _
    _ = (2 ^ #m.primeFactors) ^ 3 := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
    _ ≤ (m : ℝ) ^ 3 := pow_le_pow_left₀ (by positivity) h2' 3
