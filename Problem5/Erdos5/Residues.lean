import Mathlib

/-!
# Counting `n < x` with `m ∣ n (n + d)`

For a squarefree `m`, the congruence `n (n + d) ≡ 0 (mod m)` has `ρ(m) = 2 ^ #{p ∣ m : p ∤ d}`
solutions modulo `m`, so the number of `n < x` with `m ∣ n (n + d)` is `ρ(m) x / m + O(ρ(m))`.
This is the "remainder term" input of the sieve bound for prime pairs.  It is proved by
induction on the set of primes, splitting off one prime at a time with the Chinese remainder
theorem.
-/

open Finset

namespace Erdos5

/-- Two congruences to coprime moduli are one congruence to the product. -/
theorem exists_crt (a p r t : ℕ) (h : Nat.Coprime a p) :
    ∃ r', ∀ n, (n ≡ r [MOD a] ∧ n ≡ t [MOD p]) ↔ n ≡ r' [MOD a * p] := by
  obtain ⟨r', hr'a, hr'p⟩ := Nat.chineseRemainder h r t
  refine ⟨r', fun n => ?_⟩
  rw [← Nat.modEq_and_modEq_iff_modEq_mul h]
  exact ⟨fun ⟨h1, h2⟩ => ⟨h1.trans hr'a.symm, h2.trans hr'p.symm⟩,
    fun ⟨h1, h2⟩ => ⟨h1.trans hr'a, h2.trans hr'p⟩⟩

/-- The number of `n < x` in a residue class mod `a` is within `1` of `x / a`. -/
theorem abs_card_modEq_sub_le (x a r : ℕ) (ha : 0 < a) :
    |((#{n ∈ range x | n ≡ r [MOD a]} : ℕ) : ℝ) - x / a| ≤ 1 := by
  rw [← Nat.count_eq_card_filter_range, Nat.count_modEq_card x ha r]
  have ha' : (0 : ℝ) < a := by exact_mod_cast ha
  have h1 : ((x / a : ℕ) : ℝ) ≤ x / a := Nat.cast_div_le
  have h2 : (x : ℝ) / a < ((x / a : ℕ) : ℝ) + 1 := by
    rw [div_lt_iff₀ ha']
    have := Nat.lt_div_mul_add ha (a := x)
    have h3 : (x : ℝ) < ((x / a : ℕ) : ℝ) * a + a := by exact_mod_cast this
    linarith
  rw [abs_le]
  split_ifs <;> push_cast <;> constructor <;> linarith

open Classical in
/-- **Counting solutions.** Let `s` be a finite set of primes and `a` a positive integer coprime
to all of them.  The number of `n < x` with `n ≡ r (mod a)` and `p ∣ n (n + d)` for all
`p ∈ s` is `2 ^ e · x / (a ∏ s) + O(2 ^ e)`, where `e` is the number of `p ∈ s` not dividing
`d`. -/
theorem abs_card_sub_le (d x : ℕ) (s : Finset ℕ) (hs : ∀ p ∈ s, p.Prime) :
    ∀ a r : ℕ, 0 < a → (∀ p ∈ s, Nat.Coprime a p) →
      |((#{n ∈ range x | n ≡ r [MOD a] ∧ ∀ p ∈ s, p ∣ n * (n + d)} : ℕ) : ℝ) -
          2 ^ #{p ∈ s | ¬ p ∣ d} * x / (a * ∏ p ∈ s, p)| ≤ 2 ^ #{p ∈ s | ¬ p ∣ d} := by
  induction s using Finset.induction_on with
  | empty =>
    intro a r ha _
    simpa using abs_card_modEq_sub_le x a r ha
  | insert p s hps ih =>
    intro a r ha hcop
    have hp : p.Prime := hs p (mem_insert_self _ _)
    have hs' : ∀ q ∈ s, q.Prime := fun q hq => hs q (mem_insert_of_mem hq)
    have hap : Nat.Coprime a p := hcop p (mem_insert_self _ _)
    have hcop' : ∀ q ∈ s, Nat.Coprime (a * p) q := fun q hq =>
      Nat.Coprime.mul_left (hcop q (mem_insert_of_mem hq))
        ((Nat.coprime_primes hp (hs' q hq)).2 fun h => hps (h ▸ hq))
    have hap0 : 0 < a * p := Nat.mul_pos ha hp.pos
    have hprod' : (a : ℝ) * ((∏ q ∈ insert p s, q : ℕ) : ℝ) =
        ((a * p : ℕ) : ℝ) * ((∏ q ∈ s, q : ℕ) : ℝ) := by
      rw [prod_insert hps]; push_cast; ring
    obtain ⟨r₀, hr₀⟩ := exists_crt a p r 0 hap
    by_cases hpd : p ∣ d
    · -- `p ∣ n (n + d)` iff `p ∣ n`
      have hset : {n ∈ range x | n ≡ r [MOD a] ∧ ∀ q ∈ insert p s, q ∣ n * (n + d)} =
          {n ∈ range x | n ≡ r₀ [MOD a * p] ∧ ∀ q ∈ s, q ∣ n * (n + d)} := by
        ext n
        simp only [mem_filter, forall_mem_insert, ← hr₀ n, Nat.modEq_zero_iff_dvd]
        have : p ∣ n * (n + d) ↔ p ∣ n := by
          rw [hp.dvd_mul, Nat.dvd_add_left hpd, or_self]
        rw [this]
        tauto
      have hcard : #{q ∈ insert p s | ¬ q ∣ d} = #{q ∈ s | ¬ q ∣ d} := by
        rw [filter_insert, if_neg (not_not.2 hpd)]
      rw [hset, hcard, hprod']
      exact ih hs' (a * p) r₀ hap0 hcop'
    · -- `p ∣ n (n + d)` iff `n ≡ 0` or `n ≡ -d (mod p)`, two different classes
      obtain ⟨r₁, hr₁⟩ := exists_crt a p r (p - d % p) hap
      have hdvd : ∀ n, p ∣ n + d ↔ n ≡ p - d % p [MOD p] := by
        intro n
        have hlt := Nat.mod_lt d hp.pos
        have h0 : (p - d % p) + d ≡ 0 [MOD p] := by
          have h1 : (p - d % p) + d ≡ (p - d % p) + d % p [MOD p] :=
            Nat.ModEq.add_left _ (Nat.mod_modEq d p).symm
          rw [Nat.sub_add_cancel hlt.le] at h1
          exact h1.trans ((Nat.modEq_zero_iff_dvd).2 dvd_rfl)
        rw [← Nat.modEq_zero_iff_dvd]
        exact ⟨fun h => Nat.ModEq.add_right_cancel' d (h.trans h0.symm),
          fun h => (h.add_right d).trans h0⟩
      have hset : {n ∈ range x | n ≡ r [MOD a] ∧ ∀ q ∈ insert p s, q ∣ n * (n + d)} =
          {n ∈ range x | n ≡ r₀ [MOD a * p] ∧ ∀ q ∈ s, q ∣ n * (n + d)} ∪
          {n ∈ range x | n ≡ r₁ [MOD a * p] ∧ ∀ q ∈ s, q ∣ n * (n + d)} := by
        ext n
        simp only [mem_filter, mem_union, forall_mem_insert, ← hr₀ n, ← hr₁ n,
          Nat.modEq_zero_iff_dvd, hp.dvd_mul, hdvd n]
        tauto
      have hdisj : Disjoint
          {n ∈ range x | n ≡ r₀ [MOD a * p] ∧ ∀ q ∈ s, q ∣ n * (n + d)}
          {n ∈ range x | n ≡ r₁ [MOD a * p] ∧ ∀ q ∈ s, q ∣ n * (n + d)} := by
        rw [disjoint_left]
        intro n h0 h1
        simp only [mem_filter, ← hr₀ n, ← hr₁ n, Nat.modEq_zero_iff_dvd, ← hdvd n] at h0 h1
        exact hpd ((Nat.dvd_add_right h0.2.1.2).1 h1.2.1.2)
      have hcard : #{q ∈ insert p s | ¬ q ∣ d} = #{q ∈ s | ¬ q ∣ d} + 1 := by
        rw [filter_insert, if_pos hpd, card_insert_of_notMem]
        exact fun h => hps (mem_filter.1 h).1
      rw [hset, card_union_of_disjoint hdisj, hcard, hprod', pow_succ]
      have h0 := ih hs' (a * p) r₀ hap0 hcop'
      have h1 := ih hs' (a * p) r₁ hap0 hcop'
      rw [abs_le] at h0 h1 ⊢
      rw [Nat.cast_add, mul_div_assoc] at *
      rw [mul_assoc, mul_comm (2 : ℝ), ← mul_assoc]
      constructor <;> linarith

open Classical in
/-- For squarefree `m`, the number of `n < x` with `m ∣ n (n + d)` is
`ρ x / m + O(ρ)` with `ρ = 2 ^ #{p ∣ m : p ∤ d}`. -/
theorem abs_card_dvd_sub_le (d x m : ℕ) (hm : Squarefree m) :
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

end Erdos5
