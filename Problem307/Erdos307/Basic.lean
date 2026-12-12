import Mathlib

/-!
# Erdős Problem 307: basic structure

Are there finite sets of primes `P`, `Q` with `(∑_{p∈P} 1/p) * (∑_{q∈Q} 1/q) = 1`?

We work with the weakened hypothesis used on erdosproblems.com: the elements of `P` are pairwise
coprime positive integers, and likewise for `Q` (sets of primes are a special case).

Write `X = ∏ P`, `Y = ∏ Q`, and `num S = ∑_{s∈S} ∏_{t∈S, t≠s} t`, so `∑_{s∈S} 1/s = num S / ∏ S`.
The main result `structure_thm` says that a solution forces

* `num P = ∏ Q` and `num Q = ∏ P`, i.e. `∑_P 1/p = Y / X` and `∑_Q 1/q = X / Y`;
* `∏ P` and `∏ Q` are coprime, so `P ∪ Q` is pairwise coprime (for primes: `P`, `Q` disjoint).

Consequences: `num (P ∪ Q) = X^2 + Y^2`, so `num ± 2 ∏(P ∪ Q) = (Y ± X)^2` are both squares
(`square_test`), and `∑_{P ∪ Q} 1/s > 2` (`sum_gt_two`).
-/

namespace Erdos307

open Finset

/-- Erdős Problem 307, as asked: two finite sets of primes whose reciprocal sums multiply to 1. -/
def Statement : Prop :=
  ∃ P Q : Finset ℕ, (∀ p ∈ P, p.Prime) ∧ (∀ q ∈ Q, q.Prime) ∧
    (∑ p ∈ P, (1 : ℚ) / p) * (∑ q ∈ Q, (1 : ℚ) / q) = 1

/-- The numerator of `∑_{s∈S} 1/s` over the denominator `∏ S`. -/
def num (S : Finset ℕ) : ℕ := ∑ s ∈ S, ∏ t ∈ S.erase s, t

@[simp] lemma num_empty : num ∅ = 0 := by simp [num]

lemma num_insert {p : ℕ} {S : Finset ℕ} (hp : p ∉ S) :
    num (insert p S) = p * num S + ∏ t ∈ S, t := by
  unfold num
  rw [sum_insert hp, erase_insert hp, add_comm, mul_sum]
  congr 1
  refine sum_congr rfl fun s hs => ?_
  have hne : s ≠ p := fun h => hp (h ▸ hs)
  rw [erase_insert_of_ne hne.symm, prod_insert (fun h => hp (mem_of_mem_erase h))]

lemma num_cast {S : Finset ℕ} (hS : ∀ s ∈ S, s ≠ 0) :
    (num S : ℚ) = (∏ t ∈ S, (t : ℚ)) * ∑ s ∈ S, (1 : ℚ) / s := by
  induction S using Finset.induction_on with
  | empty => simp
  | insert p S hp ih =>
    have hp0 : (p : ℚ) ≠ 0 := by exact_mod_cast hS p (mem_insert_self p S)
    rw [num_insert hp, prod_insert hp, sum_insert hp]
    push_cast
    rw [ih fun s hs => hS s (mem_insert_of_mem hs)]
    field_simp
    ring

lemma prod_pos_of {S : Finset ℕ} (hS : ∀ s ∈ S, 0 < s) : 0 < ∏ t ∈ S, t :=
  prod_pos hS

/-- In a pairwise coprime set, `num P` is coprime to every element. -/
lemma num_coprime_mem {P : Finset ℕ} (hP : (P : Set ℕ).Pairwise Nat.Coprime) {p : ℕ}
    (hp : p ∈ P) : Nat.Coprime (num P) p := by
  have hPe : P = insert p (P.erase p) := (insert_erase hp).symm
  rw [hPe, num_insert (notMem_erase p P), Nat.coprime_mul_left_add_left]
  refine Nat.Coprime.prod_left fun i hi => ?_
  exact hP (mem_of_mem_erase hi) hp (ne_of_mem_erase hi)

lemma num_coprime_prod {P : Finset ℕ} (hP : (P : Set ℕ).Pairwise Nat.Coprime) :
    Nat.Coprime (num P) (∏ t ∈ P, t) :=
  Nat.Coprime.prod_right fun _ hp => num_coprime_mem hP hp

/-- **Structure theorem.** If `P` and `Q` are sets of pairwise coprime positive integers with
`(∑_P 1/p)(∑_Q 1/q) = 1`, then `num P = ∏ Q`, `num Q = ∏ P` and `∏ P`, `∏ Q` are coprime. -/
theorem structure_thm {P Q : Finset ℕ}
    (hP : (P : Set ℕ).Pairwise Nat.Coprime) (hQ : (Q : Set ℕ).Pairwise Nat.Coprime)
    (hP0 : ∀ p ∈ P, 0 < p) (hQ0 : ∀ q ∈ Q, 0 < q)
    (h : (∑ p ∈ P, (1 : ℚ) / p) * (∑ q ∈ Q, (1 : ℚ) / q) = 1) :
    num P = ∏ t ∈ Q, t ∧ num Q = ∏ t ∈ P, t ∧ Nat.Coprime (∏ t ∈ P, t) (∏ t ∈ Q, t) := by
  set X := ∏ t ∈ P, t
  set Y := ∏ t ∈ Q, t
  have hX : 0 < X := prod_pos hP0
  have hY : 0 < Y := prod_pos hQ0
  -- num P * num Q = X * Y
  have hab : num P * num Q = X * Y := by
    have h1 := num_cast (S := P) fun s hs => (hP0 s hs).ne'
    have h2 := num_cast (S := Q) fun s hs => (hQ0 s hs).ne'
    have : ((num P * num Q : ℕ) : ℚ) = ((X * Y : ℕ) : ℚ) := by
      push_cast
      rw [h1, h2]
      simp only [X, Y]; push_cast
      calc (∏ t ∈ P, (t : ℚ)) * (∑ s ∈ P, (1 : ℚ) / s) * ((∏ t ∈ Q, (t : ℚ)) * ∑ s ∈ Q, (1 : ℚ) / s)
          = (∏ t ∈ P, (t : ℚ)) * (∏ t ∈ Q, (t : ℚ)) *
              ((∑ s ∈ P, (1 : ℚ) / s) * ∑ s ∈ Q, (1 : ℚ) / s) := by ring
        _ = _ := by rw [h, mul_one]
    exact_mod_cast this
  have cP := num_coprime_prod hP
  have cQ := num_coprime_prod hQ
  have haY : num P ∣ Y := cP.dvd_of_dvd_mul_left ⟨num Q, by rw [← hab]⟩
  have hbX : num Q ∣ X := cQ.dvd_of_dvd_mul_left ⟨num P, by rw [mul_comm (num Q), hab]; ring⟩
  have ha_le := Nat.le_of_dvd hY haY
  have hb_le := Nat.le_of_dvd hX hbX
  have ha : num P = Y := by
    refine le_antisymm ha_le ?_
    by_contra hlt
    push Not at hlt
    have : num P * num Q < Y * X :=
      lt_of_lt_of_le (Nat.mul_lt_mul_of_lt_of_le hlt le_rfl
        (Nat.pos_of_ne_zero fun h0 => by simp [h0] at hab; omega)) (Nat.mul_le_mul le_rfl hb_le)
    rw [hab, mul_comm] at this
    exact lt_irrefl _ this
  have hb : num Q = X := by
    rw [ha] at hab
    exact Nat.eq_of_mul_eq_mul_left hY (by rw [hab]; ring)
  refine ⟨ha, hb, ?_⟩
  rw [← ha]
  exact cP.symm

/-- Reciprocal sum of a disjoint union, as a numerator. -/
lemma num_union {P Q : Finset ℕ} (hd : Disjoint P Q) (hP0 : ∀ p ∈ P, 0 < p)
    (hQ0 : ∀ q ∈ Q, 0 < q) :
    num (P ∪ Q) = num P * ∏ t ∈ Q, t + (∏ t ∈ P, t) * num Q := by
  have hPQ : ∀ s ∈ P ∪ Q, s ≠ 0 := fun s hs => by
    rcases mem_union.1 hs with h | h
    · exact (hP0 s h).ne'
    · exact (hQ0 s h).ne'
  have : (num (P ∪ Q) : ℚ) = ((num P * ∏ t ∈ Q, t + (∏ t ∈ P, t) * num Q : ℕ) : ℚ) := by
    push_cast
    rw [num_cast hPQ, num_cast (fun s hs => (hP0 s hs).ne'), num_cast (fun s hs => (hQ0 s hs).ne'),
      prod_union hd, sum_union hd]
    ring
  exact_mod_cast this

/-- For a solution in coprime positive integers with `P`, `Q` disjoint, `num (P ∪ Q) = X^2 + Y^2`. -/
theorem num_union_eq {P Q : Finset ℕ}
    (hP : (P : Set ℕ).Pairwise Nat.Coprime) (hQ : (Q : Set ℕ).Pairwise Nat.Coprime)
    (hP0 : ∀ p ∈ P, 0 < p) (hQ0 : ∀ q ∈ Q, 0 < q) (hd : Disjoint P Q)
    (h : (∑ p ∈ P, (1 : ℚ) / p) * (∑ q ∈ Q, (1 : ℚ) / q) = 1) :
    num (P ∪ Q) = (∏ t ∈ P, t) ^ 2 + (∏ t ∈ Q, t) ^ 2 := by
  obtain ⟨ha, hb, -⟩ := structure_thm hP hQ hP0 hQ0 h
  rw [num_union hd hP0 hQ0, ha, hb]
  ring

/-! ### Sets of primes -/

lemma pairwise_coprime_of_primes {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime) :
    (P : Set ℕ).Pairwise Nat.Coprime := fun a ha b hb hab =>
  (Nat.coprime_primes (hP a ha) (hP b hb)).2 hab

/-- For primes, `P` and `Q` are disjoint. -/
theorem disjoint_of_primes {P Q : Finset ℕ} (hP : ∀ p ∈ P, p.Prime) (hQ : ∀ q ∈ Q, q.Prime)
    (h : (∑ p ∈ P, (1 : ℚ) / p) * (∑ q ∈ Q, (1 : ℚ) / q) = 1) : Disjoint P Q := by
  obtain ⟨-, -, hc⟩ := structure_thm (pairwise_coprime_of_primes hP)
    (pairwise_coprime_of_primes hQ) (fun p hp => (hP p hp).pos) (fun q hq => (hQ q hq).pos) h
  rw [Finset.disjoint_left]
  intro a haP haQ
  have h1 : a ∣ Nat.gcd (∏ t ∈ P, t) (∏ t ∈ Q, t) :=
    Nat.dvd_gcd (dvd_prod_of_mem _ haP) (dvd_prod_of_mem _ haQ)
  rw [hc] at h1
  exact (hP a haP).one_lt.ne' (Nat.dvd_one.1 h1)

/-- **Square test.** For a solution in primes, with `S = P ∪ Q`, `M = ∏ S` and `N = num S`,
both `N + 2M` and `N - 2M` are perfect squares, and `N > 2M` (i.e. `∑_S 1/s > 2`). -/
theorem square_test {P Q : Finset ℕ} (hP : ∀ p ∈ P, p.Prime) (hQ : ∀ q ∈ Q, q.Prime)
    (h : (∑ p ∈ P, (1 : ℚ) / p) * (∑ q ∈ Q, (1 : ℚ) / q) = 1) :
    2 * (∏ t ∈ P ∪ Q, t) < num (P ∪ Q) ∧
    IsSquare (num (P ∪ Q) + 2 * ∏ t ∈ P ∪ Q, t) ∧
    IsSquare (num (P ∪ Q) - 2 * ∏ t ∈ P ∪ Q, t) := by
  have hd := disjoint_of_primes hP hQ h
  have hP0 : ∀ p ∈ P, 0 < p := fun p hp => (hP p hp).pos
  have hQ0 : ∀ q ∈ Q, 0 < q := fun q hq => (hQ q hq).pos
  have hN := num_union_eq (pairwise_coprime_of_primes hP) (pairwise_coprime_of_primes hQ)
    hP0 hQ0 hd h
  obtain ⟨-, -, hc⟩ := structure_thm (pairwise_coprime_of_primes hP)
    (pairwise_coprime_of_primes hQ) hP0 hQ0 h
  rw [prod_union hd, hN]
  set X := ∏ t ∈ P, t with hXdef
  set Y := ∏ t ∈ Q, t
  -- X ≠ Y: otherwise X = Y = 1, so P = ∅ and the product of sums is 0
  have hXY : X ≠ Y := by
    intro hxy
    have hX1 : X = 1 := by rw [← hxy] at hc; exact (Nat.coprime_self X).1 hc
    have hPe : P = ∅ := by
      by_contra hne
      obtain ⟨p, hp⟩ := Finset.nonempty_iff_ne_empty.2 hne
      have : p ∣ X := dvd_prod_of_mem _ hp
      rw [hX1] at this
      exact (hP p hp).one_lt.ne' (Nat.dvd_one.1 this)
    simp [hPe] at h
  clear_value X Y
  refine ⟨?_, ⟨X + Y, by ring⟩, ?_⟩
  · rcases lt_or_gt_of_ne hXY with hlt | hlt
    · nlinarith
    · nlinarith
  · rcases le_total X Y with hle | hle
    · refine ⟨Y - X, ?_⟩
      obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hle
      simp only [Nat.add_sub_cancel_left]
      have : X ^ 2 + (X + d) ^ 2 - 2 * (X * (X + d)) = d * d := by
        have e : X ^ 2 + (X + d) ^ 2 = 2 * (X * (X + d)) + d * d := by ring
        omega
      exact this
    · refine ⟨X - Y, ?_⟩
      obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hle
      simp only [Nat.add_sub_cancel_left]
      have : (Y + d) ^ 2 + Y ^ 2 - 2 * ((Y + d) * Y) = d * d := by
        have e : (Y + d) ^ 2 + Y ^ 2 = 2 * ((Y + d) * Y) + d * d := by ring
        omega
      exact this

end Erdos307
