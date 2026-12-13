/-
The prime powers up to `N` sharing a factor with `q`.
-/
import Mathlib

/-!
# Prime powers sharing a factor with the modulus

`∑_{n ≤ N, p ∣ n} Λ(n) ≤ log N` for a prime `p` (`sum_vonMangoldt_dvd_le`), and hence
`∑_{n ≤ N, (n, q) > 1} Λ(n) ≤ q log N` (`sum_vonMangoldt_not_coprime_le`).  This is the cost of
replacing a character by the primitive character inducing it; the crude factor `q` (instead of
the number of prime factors of `q`) is harmless below level `1/2`.
-/

open Finset ArithmeticFunction

namespace ElliottHalberstam

/-- `∑_{n ≤ N, p ∣ n} Λ(n) ≤ log N` for a prime `p`. -/
theorem sum_vonMangoldt_dvd_le {p : ℕ} (hp : p.Prime) (N : ℕ) :
    ∑ n ∈ Ioc 0 N with p ∣ n, Λ n ≤ Real.log N := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp
  set K := Nat.log p N with hK
  have hpK : p ^ K ≤ N := Nat.pow_log_le_self p hN.ne'
  calc ∑ n ∈ Ioc 0 N with p ∣ n, Λ n
      ≤ ∑ n ∈ (p ^ K).divisors, Λ n := by
        rw [← sum_filter_ne_zero (s := (Ioc 0 N).filter (p ∣ ·))]
        refine sum_le_sum_of_subset_of_nonneg (fun n hn ↦ ?_) fun _ _ _ ↦ vonMangoldt_nonneg
        obtain ⟨hn, hΛ⟩ := mem_filter.1 hn
        have hn' := mem_filter.1 hn
        have hnN := (mem_Ioc.1 hn'.1).2
        have hpp : IsPrimePow n := vonMangoldt_ne_zero_iff.1 hΛ
        obtain ⟨r, k, hr, hk, rfl⟩ := (isPrimePow_nat_iff n).1 hpp
        have hpr : p = r := (Nat.prime_dvd_prime_iff_eq hp hr).1 (hp.dvd_of_dvd_pow hn'.2)
        subst hpr
        have hkK : k ≤ K := Nat.le_log_of_pow_le hp.one_lt hnN
        exact Nat.mem_divisors.2 ⟨pow_dvd_pow p hkK, (pow_pos hp.pos K).ne'⟩
    _ = Real.log ((p ^ K : ℕ) : ℝ) := vonMangoldt_sum
    _ ≤ Real.log N :=
        Real.log_le_log (by exact_mod_cast pow_pos hp.pos K) (by exact_mod_cast hpK)

/-- `∑_{n ≤ N, (n, q) > 1} Λ(n) ≤ ω(q) log N`. -/
theorem sum_vonMangoldt_not_coprime_le_card {q : ℕ} (hq : q ≠ 0) (N : ℕ) :
    ∑ n ∈ Ioc 0 N with ¬ Nat.Coprime n q, Λ n ≤ q.primeFactors.card * Real.log N := by
  calc ∑ n ∈ Ioc 0 N with ¬ Nat.Coprime n q, Λ n
      ≤ ∑ n ∈ Ioc 0 N, ∑ p ∈ q.primeFactors, (if p ∣ n then Λ n else 0) := by
        rw [sum_filter]
        refine sum_le_sum fun n _ ↦ ?_
        split_ifs with hc
        · exact sum_nonneg fun p _ ↦ by split_ifs <;> [exact vonMangoldt_nonneg; exact le_rfl]
        · obtain ⟨p, hp, hpn, hpq⟩ := Nat.Prime.not_coprime_iff_dvd.1 hc
          have hmem : p ∈ q.primeFactors := Nat.mem_primeFactors.2 ⟨hp, hpq, hq⟩
          refine le_trans (le_of_eq ?_) (single_le_sum (f := fun p ↦ if p ∣ n then Λ n else 0)
            (fun p _ ↦ by split_ifs <;> [exact vonMangoldt_nonneg; exact le_rfl]) hmem)
          simp [hpn]
    _ = ∑ p ∈ q.primeFactors, ∑ n ∈ Ioc 0 N with p ∣ n, Λ n := by
        rw [sum_comm]
        exact sum_congr rfl fun p _ ↦ (sum_filter _ _).symm
    _ ≤ ∑ _p ∈ q.primeFactors, Real.log N :=
        sum_le_sum fun p hp ↦ sum_vonMangoldt_dvd_le (Nat.prime_of_mem_primeFactors hp) N
    _ = q.primeFactors.card * Real.log N := by rw [sum_const, nsmul_eq_mul]

/-- `∑_{n ≤ N, (n, q) > 1} Λ(n) ≤ q log N`. -/
theorem sum_vonMangoldt_not_coprime_le {q : ℕ} (hq : q ≠ 0) (N : ℕ) :
    ∑ n ∈ Ioc 0 N with ¬ Nat.Coprime n q, Λ n ≤ q * Real.log N := by
  refine (sum_vonMangoldt_not_coprime_le_card hq N).trans ?_
  refine mul_le_mul_of_nonneg_right ?_ (Real.log_natCast_nonneg N)
  have h : q.primeFactors.card ≤ (Ioc 0 q).card :=
    card_le_card fun p hp ↦ mem_Ioc.2
      ⟨(Nat.prime_of_mem_primeFactors hp).pos, Nat.le_of_dvd (Nat.pos_of_ne_zero hq)
        (Nat.dvd_of_mem_primeFactors hp)⟩
  rw [Nat.card_Ioc] at h
  exact_mod_cast h

end ElliottHalberstam
