import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.IntervalCases
import Mathlib.NumberTheory.Wilson
import Mathlib.Data.Nat.Factorial.DoubleFactorial
import Mathlib.Data.Nat.Factorial.SuperFactorial
open Nat Finset

/-!
# Three Wilson-type factorial congruences
Based on C. Aebi and G. Cairns, arXiv:1302.3676, Theorems 6, 2 and 5.
Tested with Lean 4.33.1 and Mathlib. Run with lake env lean WilsonFactorials.lean.
Mathlib revision 0df444a360eaa60ab8c11dca51a86af692955474.
-/
namespace WilsonFactorials

private lemma two_slots {a b m : ℕ} (ha : 0 < a) (hab : a < b) (hb : b ≤ m) :
    a * b ∣ m ! := by
  apply dvd_trans _ (factorial_dvd_factorial hb)
  obtain ⟨b | b⟩ := b
  · omega
  rw [factorial_succ, mul_comm a]
  exact mul_dvd_mul_left _ (dvd_factorial ha (by omega))

/-- Theorem 6. For a square, use the distinct factors a and 2a. -/
theorem composite_double (n : ℕ) (ho : Odd n) (hn : 9 < n) (hc : ¬ n.Prime) :
    n ∣ doubleFactorial (n - 1) := by
  obtain ⟨a, ⟨b, he⟩, ha, hlt⟩ := exists_dvd_of_not_prime2 (by omega) hc
  obtain ⟨m, hm⟩ := ho
  have hb : 2 ≤ b := by
    by_contra! h
    interval_cases b <;> simp_all
  rw [show n - 1 = 2 * m by omega, doubleFactorial_two_mul]
  apply dvd_mul_of_dvd_right
  have am : a ≤ m := by have := Nat.mul_le_mul_left a hb; omega
  have bm : b ≤ m := by have := Nat.mul_le_mul_right b ha; omega
  rw [he]
  rcases lt_trichotomy a b with h | h | h
  · exact two_slots (by omega) h bm
  · subst b
    have h5 : 5 ≤ a := by
      by_contra! h
      interval_cases a <;> omega
    have h2 : 2 * a ≤ m := by have := Nat.mul_le_mul_left a h5; omega
    exact dvd_trans (mul_dvd_mul_left a (dvd_mul_left a 2))
      (two_slots (by omega) (by omega) h2)
  · rw [mul_comm]
    exact two_slots (by omega) h am

theorem exception_nine : doubleFactorial 8 % 9 = 6 := by decide

variable {p : ℕ} [Fact p.Prime]

/-- Reflection of complementary factorials about the midpoint of 0,...,p-1. -/
lemma reflection (a b : ℕ) (h : a + b + 1 = p) :
    (a ! : ZMod p) * (b ! : ZMod p) = (-1 : ZMod p) ^ (a + 1) := by
  induction a generalizing b with
  | zero =>
    have hb : b = p - 1 := by omega
    simp [hb, ZMod.wilsons_lemma]
  | succ a ih =>
    have prev := ih (b + 1) (by omega)
    have neg : ((b + 1 : ℕ) : ZMod p) = -((a + 1 : ℕ) : ZMod p) := by
      apply eq_neg_of_add_eq_zero_left
      rw [← Nat.cast_add, show b + 1 + (a + 1) = p by omega, ZMod.natCast_self]
    rw [factorial_succ b, Nat.cast_mul, neg] at prev
    rw [factorial_succ a, Nat.cast_mul, pow_succ _ (a + 1), ← prev]
    ring

private lemma odd_product (m : ℕ) (h : 2 * m + 1 = p) :
    (∏ i ∈ range m, ((2 * i + 1)! : ZMod p)) ^ 2 = 1 := by
  let f := fun i : ℕ => ((2 * i + 1)! : ZMod p)
  change (∏ i ∈ range m, f i) ^ 2 = 1
  rw [sq]
  conv_lhs => rhs; rw [← prod_range_reflect f m]
  rw [← prod_mul_distrib]
  apply prod_eq_one
  intro i hi
  simp only [mem_range] at hi
  unfold f
  rw [reflection _ _ (by omega), show 2 * i + 1 + 1 = 2 * (i + 1) by omega, pow_mul]
  simp

/-- Theorem 2. Wilson's theorem for superfactorials. -/
theorem super_wilson (p : ℕ) (hp : p.Prime) :
    superFactorial (p - 1) ≡ doubleFactorial (p - 1) [MOD p] := by
  by_cases h : p = 2
  · subst p; decide
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨m, hm⟩ := hp.odd_of_ne_two h
  rw [← ZMod.natCast_eq_natCast_iff, show p - 1 = 2 * m by omega,
    superFactorial_two_mul, doubleFactorial_two_mul]
  simp only [Nat.cast_mul, Nat.cast_pow, Nat.cast_prod, odd_product m hm.symm, one_mul]

/-- Product of k^k for 1 ≤ k ≤ n, with empty product 1. -/
def hyperFactorial (n : ℕ) : ℕ := ∏ k ∈ Icc 1 n, k ^ k

/-- Each k occurs k times in H(n) and n+1-k times in sf(n). -/
theorem hyper_mul_super (n : ℕ) :
    hyperFactorial n * superFactorial n = (n !) ^ (n + 1) := by
  induction n with
  | zero => simp [hyperFactorial]
  | succ n ih =>
    have step : hyperFactorial (n+1) = hyperFactorial n * (n+1)^(n+1) :=
      prod_Icc_succ_top (by omega) _
    rw [step, superFactorial_succ, pow_succ _ (n + 1), factorial_succ, mul_pow]
    rw [← ih]
    ring

private lemma double_sq (m : ℕ) (h : 2 * m + 1 = p) :
    (doubleFactorial (2 * m) : ZMod p) ^ 2 = (-1 : ZMod p) ^ (m + 1) := by
  have two : (2 : ZMod p) ≠ 0 := by
    have hp := (Fact.out : p.Prime).two_le
    have lt : 2 < p := by omega
    rw [← Nat.cast_two (R := ZMod p), Ne, ZMod.natCast_eq_zero_iff]
    exact Nat.not_dvd_of_pos_of_lt (by omega) lt
  rw [doubleFactorial_two_mul, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat,
    mul_pow, ← pow_mul, mul_comm m 2, show 2 * m = p - 1 by omega,
    ZMod.pow_card_sub_one_eq_one two, one_mul, sq, reflection m m (by omega)]

/-- Theorem 5. The sign of the hyperfactorial congruence depends on p modulo 4. -/
theorem hyper_wilson (p : ℕ) (hp : p.Prime) (ho : Odd p) :
    (hyperFactorial (p - 1) : ZMod p) =
      (-1 : ZMod p) ^ ((p - 1) / 2) * (doubleFactorial (p - 1) : ZMod p) := by
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨m, hm⟩ := ho
  have hd := (ZMod.natCast_eq_natCast_iff _ _ p).mpr (super_wilson p hp)
  have prod := congrArg (fun x : ℕ => (x : ZMod p)) (hyper_mul_super (p - 1))
  have hp2 := hp.two_le
  simp only [Nat.cast_mul, Nat.cast_pow, hd, show p - 1 + 1 = p by omega,
    ZMod.wilsons_lemma, ZMod.pow_card] at prod
  rw [show p - 1 = 2 * m by omega] at prod ⊢
  have nz : (doubleFactorial (2 * m) : ZMod p) ≠ 0 := by
    intro he
    rw [he, mul_zero] at prod
    exact neg_ne_zero.mpr one_ne_zero prod.symm
  apply mul_right_cancel₀ nz
  rw [prod, show 2 * m / 2 = m by omega, mul_assoc, ← sq, double_sq m hm.symm,
    pow_succ, ← mul_assoc, ← mul_pow]
  simp

end WilsonFactorials

#print axioms WilsonFactorials.composite_double
#print axioms WilsonFactorials.exception_nine
#print axioms WilsonFactorials.super_wilson
#print axioms WilsonFactorials.hyper_wilson
