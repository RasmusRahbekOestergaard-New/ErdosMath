/-
Sums of a non-principal Dirichlet character over intervals.
-/
import Mathlib

/-!
# Sums of a non-principal character over intervals

A non-principal Dirichlet character `χ` mod `q` sums to zero over any `q` consecutive integers
(`sum_char_Ico_period`), so its sum over any interval is at most `q` in absolute value
(`norm_sum_char_Ico_le`).  This is the trivial form of the Pólya–Vinogradov inequality; it is what
the type I sums in the proof of Bombieri–Vinogradov need, up to a logarithm.
-/

open Finset

namespace ElliottHalberstam

variable {q : ℕ} [NeZero q]

/-- A sum over a complete set of residues `0, …, q − 1` is a sum over `ZMod q`. -/
theorem sum_range_zmod {M : Type*} [AddCommMonoid M] (f : ZMod q → M) :
    ∑ n ∈ range q, f (n : ZMod q) = ∑ j : ZMod q, f j := by
  refine sum_nbij' (fun n ↦ (n : ZMod q)) ZMod.val (fun _ _ ↦ mem_univ _)
    (fun j _ ↦ mem_range.2 (ZMod.val_lt j)) (fun n hn ↦ ZMod.val_natCast_of_lt (mem_range.1 hn))
    (fun j _ ↦ ZMod.natCast_zmod_val j) (fun _ _ ↦ rfl)

/-- A sum over any `q` consecutive integers is a sum over `ZMod q`. -/
theorem sum_Ico_period (f : ZMod q → ℂ) (N : ℕ) :
    ∑ n ∈ Ico N (N + q), f (n : ZMod q) = ∑ j : ZMod q, f j := by
  induction N with
  | zero => rw [zero_add, ← range_eq_Ico, sum_range_zmod]
  | succ N ih =>
    have hq : 0 < q := NeZero.pos q
    rw [← ih, show N + 1 + q = N + q + 1 by ring, sum_Ico_succ_top (by omega),
      sum_eq_sum_Ico_succ_bot (show N < N + q by omega)]
    have : ((N + q : ℕ) : ZMod q) = (N : ZMod q) := by simp
    rw [this, add_comm]

/-- A non-principal character sums to zero over `q` consecutive integers. -/
theorem sum_char_Ico_period {χ : DirichletCharacter ℂ q} (hχ : χ ≠ 1) (N : ℕ) :
    ∑ n ∈ Ico N (N + q), χ (n : ZMod q) = 0 := by
  rw [sum_Ico_period (fun j ↦ χ j) N]
  exact MulChar.sum_eq_zero_of_ne_one hχ

/-- The sum of a non-principal character over `[a, a + L)` is at most `q` in absolute value. -/
theorem norm_sum_char_Ico_add_le {χ : DirichletCharacter ℂ q} (hχ : χ ≠ 1) (a L : ℕ) :
    ‖∑ n ∈ Ico a (a + L), χ (n : ZMod q)‖ ≤ q := by
  induction L using Nat.strong_induction_on generalizing a with
  | _ L ih =>
    by_cases hL : L < q
    · refine (norm_sum_le _ _).trans ?_
      calc ∑ n ∈ Ico a (a + L), ‖χ (n : ZMod q)‖ ≤ ∑ _n ∈ Ico a (a + L), (1 : ℝ) :=
            sum_le_sum fun n _ ↦ χ.norm_le_one _
        _ ≤ q := by
            rw [sum_const, Nat.card_Ico, nsmul_eq_mul, mul_one]
            exact_mod_cast (by omega : a + L - a ≤ q)
    · have hq : 0 < q := NeZero.pos q
      have h := ih (L - q) (by omega) (a + q)
      rw [← sum_Ico_consecutive _ (show a ≤ a + q by omega) (show a + q ≤ a + L by omega),
        sum_char_Ico_period hχ, zero_add]
      rwa [show a + q + (L - q) = a + L by omega] at h

/-- The sum of a non-principal character over any interval `[a, b)` is at most `q` in absolute
value. -/
theorem norm_sum_char_Ico_le {χ : DirichletCharacter ℂ q} (hχ : χ ≠ 1) (a b : ℕ) :
    ‖∑ n ∈ Ico a b, χ (n : ZMod q)‖ ≤ q := by
  by_cases hab : a ≤ b
  · have h := norm_sum_char_Ico_add_le hχ a (b - a)
    rwa [show a + (b - a) = b by omega] at h
  · rw [Ico_eq_empty (by omega), sum_empty, norm_zero]
    exact Nat.cast_nonneg q

omit [NeZero q] in
/-- Abel summation as an inequality: if all the tail sums `∑_{k ≤ n < N} c_n` are at most `B` in
absolute value and `f` is monotone with `f a ≥ 0`, then
`|∑_{a ≤ n < N} c_n f(n)| ≤ B f(N − 1)`. -/
theorem norm_sum_mul_le_of_tail (c : ℕ → ℂ) (B : ℝ) (N : ℕ)
    (hB : ∀ k, ‖∑ n ∈ Ico k N, c n‖ ≤ B) :
    ∀ (L a : ℕ) (f : ℕ → ℝ), Monotone f → 0 ≤ f a → a + L + 1 = N →
      ‖∑ n ∈ Ico a N, c n * (f n : ℂ)‖ ≤ B * f (N - 1) := by
  intro L
  induction L with
  | zero =>
    intro a f _ hfa haN
    have h := hB a
    rw [show N = a + 1 by omega, Nat.Ico_succ_singleton, sum_singleton] at h ⊢
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hfa,
      Nat.add_sub_cancel]
    exact mul_le_mul_of_nonneg_right h hfa
  | succ L ih =>
    intro a f hf hfa haN
    have hsplit : ∑ n ∈ Ico a N, c n * (f n : ℂ) =
        (∑ n ∈ Ico a N, c n) * (f a : ℂ) +
          ∑ n ∈ Ico (a + 1) N, c n * ((f n - f a : ℝ) : ℂ) := by
      have h1 : ∑ n ∈ Ico a N, c n * ((f n - f a : ℝ) : ℂ) =
          ∑ n ∈ Ico (a + 1) N, c n * ((f n - f a : ℝ) : ℂ) := by
        rw [sum_eq_sum_Ico_succ_bot (by omega : a < N)]
        simp
      rw [← h1, sum_mul, ← sum_add_distrib]
      refine sum_congr rfl fun n _ ↦ ?_
      push_cast; ring
    have h2 := ih (a + 1) (fun n ↦ f n - f a) (fun m n hmn ↦ sub_le_sub_right (hf hmn) _)
      (sub_nonneg.2 (hf (Nat.le_succ a))) (by omega)
    rw [hsplit]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hfa]
    have h3 := mul_le_mul_of_nonneg_right (hB a) hfa
    have h4 : B * f (N - 1) = B * f a + B * (f (N - 1) - f a) := by ring
    rw [h4]
    exact add_le_add h3 h2

/-- `|∑_{1 ≤ m ≤ Y} χ(m) log m| ≤ q log Y` for a non-principal character `χ` mod `q`. -/
theorem norm_sum_char_mul_log_le {χ : DirichletCharacter ℂ q} (hχ : χ ≠ 1) (Y : ℕ) :
    ‖∑ m ∈ Ico 1 (Y + 1), χ (m : ZMod q) * (Real.log m : ℂ)‖ ≤ q * Real.log Y := by
  rcases Nat.eq_zero_or_pos Y with rfl | hY
  · simp
  have hmono : Monotone fun n : ℕ ↦ Real.log n := by
    intro m n hmn
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · simpa using Real.log_natCast_nonneg n
    · exact Real.log_le_log (by exact_mod_cast hm) (by exact_mod_cast hmn)
  have h := norm_sum_mul_le_of_tail (fun n ↦ χ (n : ZMod q)) q (Y + 1)
    (fun k ↦ norm_sum_char_Ico_le hχ k (Y + 1)) (Y - 1) 1 (fun n : ℕ ↦ Real.log n) hmono
    (by simp) (by omega)
  simpa using h

end ElliottHalberstam
