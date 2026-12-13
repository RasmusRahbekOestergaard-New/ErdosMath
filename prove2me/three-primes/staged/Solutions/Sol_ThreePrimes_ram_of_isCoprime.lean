import Mathlib
import Definitions.Def_TP_ThreePrimes_Ramanujan
import Theorems.Thm_ThreePrimes_ram_eq_sum_divisors

open Finset ArithmeticFunction
open scoped ArithmeticFunction.Moebius ArithmeticFunction.zeta
open ThreePrimes
theorem solution {q : ℕ} (hq : 0 < q) {a : ℤ} (ha : IsCoprime a q) :
    ram q a = ((μ q : ℤ) : ℂ) := by
  rw [ram_eq_sum_divisors hq]
  have : q.divisors.filter (fun d : ℕ ↦ (d : ℤ) ∣ a) = {1} := by
    ext d
    simp only [mem_filter, Nat.mem_divisors, mem_singleton]
    constructor
    · rintro ⟨⟨hdq, _⟩, hda⟩
      have h1 : (d : ℤ) ∣ q := by exact_mod_cast hdq
      have hu := ha.isUnit_of_dvd' hda h1
      rw [Int.isUnit_iff] at hu
      omega
    · rintro rfl
      exact ⟨⟨one_dvd _, hq.ne'⟩, one_dvd _⟩
  rw [this, sum_singleton, Nat.div_one]
  simp
