/-
Lemma 2.1 (polynomial blocks) and Appendix E (implementing the weighted fit).

* `toom_unique`: the product of two polynomials of degree below `b` is the only polynomial of degree
  below `2b − 1` taking the values `p(x) q(x)` at `2b − 1` distinct points (Lemma 2.1, "evaluate the
  block variable at `2b − 1` distinct small integers. Interpolate the product").
* `block_inverse_mul`, `mul_block_inverse`: the recursive inverse of Appendix E,
  `[[D, E], [C, F]]⁻¹ = [[P + PEQCP, −PEQ], [−QCP, Q]]` with `P = D⁻¹`, `Q = (F − CPE)⁻¹`.
* `ball_radius`: if the volume grows by a factor above `1 + 1/N` per layer, from `1` up to at most
  `V`, the radius `R` satisfies `2^⌊R/N⌋ ≤ V` (Appendix E, "Thus the radius is `Õ(n^a)`").
-/
import Mathlib

namespace MinPlusLiu

open Polynomial Matrix

/-- Lemma 2.1: values at `2b − 1` distinct points determine the product of two polynomials of degree
below `b` among polynomials of degree below `2b − 1`. -/
theorem toom_unique {F : Type*} [Field F] (b : ℕ) (p q R : F[X]) (hp : p.degree < b)
    (hq : q.degree < b) (hR : R.degree < (2 * b - 1 : ℕ)) (s : Finset F) (hs : s.card = 2 * b - 1)
    (heval : ∀ x ∈ s, R.eval x = p.eval x * q.eval x) : R = p * q := by
  apply Polynomial.eq_of_degree_sub_lt_of_eval_finset_eq s
  · rw [hs]
    have hpq : (p * q).degree < (2 * b - 1 : ℕ) := by
      rcases eq_or_ne p 0 with h0 | h0
      · simp [h0]
      rcases eq_or_ne q 0 with h1 | h1
      · simp [h1]
      rw [Polynomial.degree_mul, Polynomial.degree_eq_natDegree h0,
        Polynomial.degree_eq_natDegree h1]
      rw [Polynomial.degree_eq_natDegree h0, Nat.cast_lt] at hp
      rw [Polynomial.degree_eq_natDegree h1, Nat.cast_lt] at hq
      rw [← Nat.cast_add, Nat.cast_lt]
      omega
    exact lt_of_le_of_lt (Polynomial.degree_sub_le _ _) (max_lt hR hpq)
  · intro x hx; rw [heval x hx, Polynomial.eval_mul]

variable {m n α : Type*} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n] [Ring α]

/-- Appendix E, the block inverse of the recursive solve: with `P` a two-sided inverse of `D` and
`Q` a two-sided inverse of the Schur complement `F − C P E`, the displayed matrix is a right
inverse of `[[D, E], [C, F]]`. -/
theorem mul_block_inverse (D : Matrix m m α) (E : Matrix m n α) (C : Matrix n m α) (F : Matrix n n α)
    (P : Matrix m m α) (Q : Matrix n n α) (hDP : D * P = 1)
    (hSQ : (F - C * P * E) * Q = 1) :
    fromBlocks D E C F * fromBlocks (P + P * E * Q * C * P) (-(P * E * Q)) (-(Q * C * P)) Q = 1 := by
  rw [fromBlocks_multiply, ← fromBlocks_one]
  have hSQ' : F * Q = 1 + C * P * E * Q := by
    rw [Matrix.sub_mul] at hSQ; rw [← hSQ]; abel
  congr 1 <;>
    simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_neg, Matrix.neg_mul, ← Matrix.mul_assoc,
      hDP, hSQ', Matrix.one_mul] <;> abel

/-- Appendix E: the displayed matrix is also a left inverse. -/
theorem block_inverse_mul (D : Matrix m m α) (E : Matrix m n α) (C : Matrix n m α) (F : Matrix n n α)
    (P : Matrix m m α) (Q : Matrix n n α) (hPD : P * D = 1)
    (hQS : Q * (F - C * P * E) = 1) :
    fromBlocks (P + P * E * Q * C * P) (-(P * E * Q)) (-(Q * C * P)) Q * fromBlocks D E C F = 1 := by
  rw [fromBlocks_multiply, ← fromBlocks_one]
  have hQF : Q * F = 1 + Q * C * P * E := by
    rw [Matrix.mul_sub] at hQS; rw [← hQS]; simp only [← Matrix.mul_assoc]; abel
  congr 1 <;>
    simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_assoc,
      hPD, hQF, Matrix.mul_one] <;> abel

/-- Appendix E, ball growing: if the volume starts at `v₀ ≥ 1`, grows by a factor greater than
`1 + 1/N` with each of `R` layers, and ends at most `V`, then `2^⌊R/N⌋ ≤ V`; the radius is
`O(N log V)`. -/
theorem ball_radius (N R : ℕ) (hN : 0 < N) (v : ℕ → ℝ) (V : ℝ) (h0 : 1 ≤ v 0)
    (hgrow : ∀ i < R, (1 + 1 / (N : ℝ)) * v i < v (i + 1)) (hV : v R ≤ V) :
    (2 : ℝ) ^ (R / N) ≤ V := by
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  set a : ℝ := 1 + 1 / (N : ℝ)
  have ha : 1 ≤ a := by
    have : 0 ≤ 1 / (N : ℝ) := by positivity
    simp only [a]; linarith
  -- `v i ≥ aⁱ`
  have hpow : ∀ i ≤ R, a ^ i ≤ v i := by
    intro i hi
    induction i with
    | zero => simpa using h0
    | succ i ih =>
      have := hgrow i (by omega)
      have hih := ih (by omega)
      rw [pow_succ]
      have : 0 ≤ a := by linarith
      nlinarith
  -- `a^N ≥ 2` by Bernoulli
  have hbern : (2 : ℝ) ≤ a ^ N := by
    have := one_add_mul_le_pow (show (-2 : ℝ) ≤ 1 / (N : ℝ) by
      have : 0 ≤ 1 / (N : ℝ) := by positivity
      linarith) N
    have e : (1 : ℝ) + N * (1 / N) = 2 := by field_simp; ring
    rw [e] at this; exact this
  calc (2 : ℝ) ^ (R / N) ≤ (a ^ N) ^ (R / N) := pow_le_pow_left₀ (by norm_num) hbern _
    _ = a ^ (N * (R / N)) := by rw [pow_mul]
    _ ≤ a ^ R := pow_le_pow_right₀ ha (Nat.mul_div_le R N)
    _ ≤ v R := hpow R le_rfl
    _ ≤ V := hV

end MinPlusLiu
