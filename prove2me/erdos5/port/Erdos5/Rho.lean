import Mathlib

/-!
# The local density `ρ_d` for the pair `n, n + d`

`rho d m` is the completely multiplicative function with `ρ(p) = 1` if `p ∣ d` and `ρ(p) = 2`
otherwise; `ρ(p)` is the number of solutions of `n (n + d) ≡ 0 (mod p)`.  It dominates the
number of divisors of `m` that are coprime to `d`.
-/

open Finset

namespace Erdos5

/-- The completely multiplicative function with `ρ(p) = 1` for `p ∣ d` and `ρ(p) = 2`
otherwise. -/
noncomputable def rho (d m : ℕ) : ℝ :=
  m.factorization.prod fun p k => (if p ∣ d then (1 : ℝ) else 2) ^ k

theorem rho_one (d : ℕ) : rho d 1 = 1 := by simp [rho]

theorem rho_mul (d : ℕ) {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) :
    rho d (a * b) = rho d a * rho d b := by
  unfold rho
  rw [Nat.factorization_mul ha hb]
  exact Finsupp.prod_add_index' (fun _ => pow_zero _) fun _ _ _ => pow_add _ _ _

theorem rho_prime (d : ℕ) {p : ℕ} (hp : p.Prime) :
    rho d p = if p ∣ d then 1 else 2 := by
  unfold rho
  rw [hp.factorization, Finsupp.prod_single_index]
  · rw [pow_one]
  · exact pow_zero _

theorem rho_pos (d m : ℕ) : 0 < rho d m := by
  unfold rho
  exact Finset.prod_pos fun p _ => pow_pos (by split_ifs <;> norm_num) _

open Classical in
/-- For squarefree `m`, `ρ(m) = 2 ^ #{p ∣ m : p ∤ d}`. -/
theorem rho_of_squarefree (d : ℕ) {m : ℕ} (hm : Squarefree m) :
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

open Classical in
/-- The number of divisors of `m` divisible by no prime factor of `d` is at most `ρ_d(m)`. -/
theorem card_divisors_coprime_le (d : ℕ) (hd : d ≠ 0) (m : ℕ) (hm : m ≠ 0) :
    ((#{b ∈ m.divisors | ∀ p ∈ d.primeFactors, ¬ p ∣ b} : ℕ) : ℝ) ≤ rho d m := by
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    rcases eq_or_ne m 1 with rfl | hm1
    · rw [rho_one]
      have : #{b ∈ Nat.divisors 1 | ∀ p ∈ d.primeFactors, ¬ p ∣ b} ≤ 1 := by
        refine (card_filter_le _ _).trans ?_
        simp
      exact_mod_cast this
    · set p := m.minFac with hp
      have hpp : p.Prime := Nat.minFac_prime hm1
      obtain ⟨m', hm'⟩ : p ∣ m := Nat.minFac_dvd m
      have hm'0 : m' ≠ 0 := by rintro rfl; simp at hm'; exact hm hm'
      have hlt : m' < m := by
        rw [hm']; exact lt_mul_of_one_lt_left (Nat.pos_of_ne_zero hm'0) hpp.one_lt
      have hih := ih m' hlt hm'0
      have hrho : rho d m = (if p ∣ d then 1 else 2) * rho d m' := by
        rw [hm', rho_mul d hpp.ne_zero hm'0, rho_prime d hpp]
      set D : ℕ → Finset ℕ := fun k => {b ∈ k.divisors | ∀ q ∈ d.primeFactors, ¬ q ∣ b} with hD
      have hnotdvd : ∀ b, b ∣ p * m' → ¬ p ∣ b → b ∣ m' := fun b hb hpb =>
        (Nat.Coprime.dvd_of_dvd_mul_left ((Nat.coprime_comm.1
          ((Nat.Prime.coprime_iff_not_dvd hpp).2 hpb))) hb)
      by_cases hpd : p ∣ d
      · have hsub : D m ⊆ D m' := by
          intro b hb
          simp only [hD, mem_filter, Nat.mem_divisors] at hb ⊢
          have hpb : ¬ p ∣ b := hb.2 p (Nat.mem_primeFactors.2 ⟨hpp, hpd, hd⟩)
          exact ⟨⟨hnotdvd b (hm' ▸ hb.1.1) hpb, hm'0⟩, hb.2⟩
        rw [hrho, if_pos hpd, one_mul]
        exact le_trans (by exact_mod_cast card_le_card hsub) hih
      · have hsub : D m ⊆ D m' ∪ (D m').image (p * ·) := by
          intro b hb
          simp only [hD, mem_filter, Nat.mem_divisors, mem_union, mem_image] at hb ⊢
          by_cases hpb : p ∣ b
          · right
            obtain ⟨c, rfl⟩ := hpb
            refine ⟨c, ⟨⟨?_, hm'0⟩, fun q hq hqc => hb.2 q hq (hqc.mul_left p)⟩, rfl⟩
            have := hb.1.1
            rw [hm'] at this
            exact (Nat.mul_dvd_mul_iff_left hpp.pos).1 this
          · exact Or.inl ⟨⟨hnotdvd b (hm' ▸ hb.1.1) hpb, hm'0⟩, hb.2⟩
        rw [hrho, if_neg hpd]
        have hcard : #(D m) ≤ #(D m') + #(D m') :=
          (card_le_card hsub).trans ((card_union_le _ _).trans
            (Nat.add_le_add_left card_image_le _))
        have : ((#(D m) : ℕ) : ℝ) ≤ #(D m') + #(D m') := by exact_mod_cast hcard
        linarith

end Erdos5
