import Mathlib
import Definitions.Def_Sieve_SelbergBounds_defs
import Theorems.Thm_SelbergSieve_selberg_bound_simple
import Definitions.Def_E5_TwinSieve
import Theorems.Thm_Erdos5_SieveAux_prime_dvd_primorial_iff

section
open Finset
open scoped ArithmeticFunction.omega

namespace Erdos5

theorem mul_add_injective (d : ℕ) : Function.Injective fun n : ℕ => n * (n + d) := by
  have hmono : StrictMono fun n : ℕ => n * (n + d) := fun a b hab =>
    Nat.mul_lt_mul_of_lt_of_le hab (by omega) (by omega)
  exact hmono.injective

variable (d x Y : ℕ) (hd : Even d) (hY : 1 ≤ Y)

end Erdos5
end

open Finset
open scoped ArithmeticFunction.omega
open Erdos5
variable (d x Y : ℕ) (hd : Even d) (hY : 1 ≤ Y)
open Classical
theorem solution :
    ((#{n ∈ range x | n.Prime ∧ (n + d).Prime} : ℕ) : ℝ) ≤
      Y + 1 + BoundingSieve.siftedSum (s := (twinSieve d x Y hd hY).toBoundingSieve) := by
  have hsift : BoundingSieve.siftedSum (s := (twinSieve d x Y hd hY).toBoundingSieve) =
      #{n ∈ range x | Nat.Coprime (primorial Y) (n * (n + d))} := by
    unfold BoundingSieve.siftedSum
    show ∑ e ∈ (range x).image (fun n => n * (n + d)),
      (if Nat.Coprime (primorial Y) e then (1 : ℝ) else 0) = _
    rw [sum_image fun a _ b _ h => mul_add_injective d h, ← sum_filter, sum_const, nsmul_eq_mul,
      mul_one]
  rw [hsift]
  have hsub : {n ∈ range x | n.Prime ∧ (n + d).Prime} ⊆
      range (Y + 1) ∪ {n ∈ range x | Nat.Coprime (primorial Y) (n * (n + d))} := by
    intro n hn
    rw [mem_filter] at hn
    rw [mem_union, mem_range, mem_filter]
    by_cases hnY : n < Y + 1
    · exact Or.inl hnY
    · refine Or.inr ⟨hn.1, ?_⟩
      have hcop : ∀ q : ℕ, q.Prime → Y < q → Nat.Coprime (primorial Y) q := by
        intro q hq hYq
        rw [Nat.coprime_comm, hq.coprime_iff_not_dvd, Erdos5.SieveAux.prime_dvd_primorial_iff _ _ hq]
        omega
      exact Nat.Coprime.mul_right (hcop n hn.2.1 (by omega)) (hcop _ hn.2.2 (by omega))
  have := (card_le_card hsub).trans (card_union_le _ _)
  rw [card_range] at this
  exact_mod_cast this
