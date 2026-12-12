import Mathlib

/-!
# 61-smooth numbers: elementary facts and growth of the counting function

`S = Nat.smoothNumbers 62` is the set of positive integers whose prime factors are all at most
61. `Ψ x` counts the elements of `S` in `[1, x]`.

The main result here is `exists_ratio_small`: along `Y = 67^j` there are arbitrarily large `j`
with `Ψ (67 Y) ≤ 1.01 Ψ Y`. It follows from the polynomial bound `Ψ (2^L) ≤ (L+1)^18`, proved by
sending a smooth number to its vector of exponents.
-/

open Finset Filter Topology

open scoped Classical

namespace Erdos488

/-- The 61-smooth numbers. -/
abbrev S : Set ℕ := Nat.smoothNumbers 62

/-- `Ψ x` is the number of 61-smooth integers in `[1, x]`. -/
noncomputable def Ψ (x : ℕ) : ℕ := #{u ∈ Icc 1 x | u ∈ S}

lemma prime_lt_of_mem_S {u p : ℕ} (hu : u ∈ S) (hp : p.Prime) (hpu : p ∣ u) : p < 62 :=
  Nat.mem_smoothNumbers'.1 hu p hp hpu

lemma pos_of_mem_S {u : ℕ} (hu : u ∈ S) : 0 < u :=
  Nat.pos_of_ne_zero (Nat.ne_zero_of_mem_smoothNumbers hu)

/-- Every positive integer below 67 is 61-smooth (62, …, 66 are not prime). -/
lemma mem_S_of_lt_67 {t : ℕ} (ht : 0 < t) (ht' : t < 67) : t ∈ S := by
  rw [Nat.mem_smoothNumbers']
  intro p hp hpt
  have : p ≤ 66 := (Nat.le_of_dvd ht hpt).trans (by omega)
  by_contra h
  interval_cases p <;> norm_num at hp

lemma two_pow_mem_S (i : ℕ) : 2 ^ i ∈ S := by
  rw [Nat.mem_smoothNumbers']
  intro p hp hpi
  rw [(Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).1 (hp.dvd_of_dvd_pow hpi)]
  norm_num

lemma one_mem_S : 1 ∈ S := by simpa using two_pow_mem_S 0

lemma Ψ_mono {x y : ℕ} (h : x ≤ y) : Ψ x ≤ Ψ y := by
  unfold Ψ
  exact card_le_card (filter_subset_filter _ (Icc_subset_Icc le_rfl h))

lemma one_le_Ψ {x : ℕ} (hx : 1 ≤ x) : 1 ≤ Ψ x := by
  unfold Ψ
  exact card_pos.2 ⟨1, by simp [hx, one_mem_S]⟩

/-- Lower bound from the powers of two. -/
lemma le_Ψ_two_pow (L : ℕ) : L + 1 ≤ Ψ (2 ^ L) := by
  unfold Ψ
  have hinj : Set.InjOn (fun i : ℕ => 2 ^ i) (range (L + 1) : Set ℕ) :=
    fun a _ b _ h => Nat.pow_right_injective le_rfl h
  rw [← card_range (L + 1), ← card_image_of_injOn hinj]
  apply card_le_card
  intro x hx
  simp only [mem_image, mem_range] at hx
  obtain ⟨i, hi, rfl⟩ := hx
  simp only [mem_filter, mem_Icc]
  exact ⟨⟨Nat.one_le_two_pow, Nat.pow_le_pow_right (by norm_num) (by omega)⟩, two_pow_mem_S i⟩

/-- Upper bound: a smooth number up to `2^L` is determined by its exponents at the primes below
62, each of which is at most `L`. -/
lemma Ψ_two_pow_le (L : ℕ) : Ψ (2 ^ L) ≤ (L + 1) ^ (Nat.primesBelow 62).card := by
  unfold Ψ
  set P := Nat.primesBelow 62
  let f : ℕ → (P → ℕ) := fun u p => u.factorization p
  have hcard : #(Fintype.piFinset fun _ : P => range (L + 1)) = (L + 1) ^ P.card := by
    simp [Fintype.card_piFinset]
  rw [← hcard]
  apply card_le_card_of_injOn f
  · intro u hu
    obtain ⟨⟨hu1, hu2⟩, hu3⟩ := And.imp_left mem_Icc.1 (mem_filter.1 (mem_coe.1 hu))
    simp only [mem_coe, Fintype.mem_piFinset, mem_range]
    intro p
    have hp : (p : ℕ).Prime := (Nat.mem_primesBelow.1 p.2).2
    have h1 : 2 ^ u.factorization p ≤ u :=
      (Nat.pow_le_pow_left hp.two_le _).trans
        (Nat.le_of_dvd hu1 (Nat.ordProj_dvd u p))
    have h2 : 2 ^ u.factorization p ≤ 2 ^ L := h1.trans hu2
    have := (Nat.pow_le_pow_iff_right (by norm_num : 1 < 2)).1 h2
    show u.factorization p < L + 1
    omega
  · intro a ha b hb hab
    obtain ⟨⟨ha1, -⟩, ha3⟩ := And.imp_left mem_Icc.1 (mem_filter.1 (mem_coe.1 ha))
    obtain ⟨⟨hb1, -⟩, hb3⟩ := And.imp_left mem_Icc.1 (mem_filter.1 (mem_coe.1 hb))
    apply Nat.eq_of_factorization_eq (by omega) (by omega)
    intro p
    by_cases hp : p.Prime
    · by_cases hp62 : p < 62
      · have hmem : p ∈ P := Nat.mem_primesBelow.2 ⟨hp62, hp⟩
        exact congrFun hab ⟨p, hmem⟩
      · have hna : ¬ p ∣ a := fun h => hp62 (prime_lt_of_mem_S ha3 hp h)
        have hnb : ¬ p ∣ b := fun h => hp62 (prime_lt_of_mem_S hb3 hp h)
        rw [Nat.factorization_eq_zero_of_not_dvd hna, Nat.factorization_eq_zero_of_not_dvd hnb]
    · rw [Nat.factorization_eq_zero_of_not_prime _ hp, Nat.factorization_eq_zero_of_not_prime _ hp]

lemma Ψ_67_pow_le (j : ℕ) : Ψ (67 ^ j) ≤ (7 * j + 1) ^ (Nat.primesBelow 62).card := by
  calc Ψ (67 ^ j) ≤ Ψ (2 ^ (7 * j)) := Ψ_mono (by
          rw [pow_mul]; exact Nat.pow_le_pow_left (by norm_num) j)
    _ ≤ _ := Ψ_two_pow_le _

lemma le_Ψ_67_pow (j : ℕ) : j + 1 ≤ Ψ (67 ^ j) :=
  (le_Ψ_two_pow j).trans (Ψ_mono (Nat.pow_le_pow_left (by norm_num) j))

/-- Along powers of 67, `Ψ` cannot grow by a factor `1.01` at every step from some point on:
it would grow exponentially, while `Ψ (67^j)` is at most polynomial in `j`. -/
theorem exists_ratio_small (j₀ : ℕ) :
    ∃ j ≥ j₀, (Ψ (67 ^ (j + 1)) : ℝ) ≤ 1.01 * Ψ (67 ^ j) := by
  by_contra h
  push Not at h
  set π := (Nat.primesBelow 62).card
  -- exponential lower bound
  have hgrow : ∀ k : ℕ, (1.01 : ℝ) ^ k ≤ Ψ (67 ^ (j₀ + k)) := by
    intro k
    induction k with
    | zero =>
      simpa using (Nat.one_le_cast.2 (one_le_Ψ (Nat.one_le_pow _ _ (by norm_num))) : (1 : ℝ) ≤ _)
    | succ k ih =>
      have := h (j₀ + k) (by omega)
      rw [pow_succ, ← add_assoc]
      nlinarith
  -- polynomial upper bound, so (1.01)^k ≤ 8^π k^π for large k
  have hpoly : ∀ k : ℕ, 7 * j₀ + 1 ≤ k → (1.01 : ℝ) ^ k ≤ 8 ^ π * (k : ℝ) ^ π := by
    intro k hk
    have h1 := hgrow k
    have h2 : (Ψ (67 ^ (j₀ + k)) : ℝ) ≤ ((7 * (j₀ + k) + 1 : ℕ) : ℝ) ^ π := by
      exact_mod_cast Ψ_67_pow_le (j₀ + k)
    have h3 : ((7 * (j₀ + k) + 1 : ℕ) : ℝ) ≤ 8 * k := by
      have : 7 * (j₀ + k) + 1 ≤ 8 * k := by omega
      exact_mod_cast this
    calc (1.01 : ℝ) ^ k ≤ ((7 * (j₀ + k) + 1 : ℕ) : ℝ) ^ π := h1.trans h2
      _ ≤ (8 * k) ^ π := pow_le_pow_left₀ (by positivity) h3 _
      _ = 8 ^ π * (k : ℝ) ^ π := by rw [mul_pow]
  have ht := tendsto_pow_const_div_const_pow_of_one_lt π (by norm_num : (1 : ℝ) < 1.01)
  have hev := (tendsto_order.1 ht).2 (1 / 8 ^ π) (by positivity)
  obtain ⟨k, hk2, hk1⟩ := (hev.and (eventually_ge_atTop (7 * j₀ + 1))).exists
  have hp := hpoly k hk1
  have hpos : (0 : ℝ) < 1.01 ^ k := by positivity
  rw [div_lt_div_iff₀ hpos (by positivity)] at hk2
  nlinarith [pow_pos (by norm_num : (0 : ℝ) < 8) π]

end Erdos488
