import Submission.Close.Layer.Signs
import Mathlib.Data.Nat.Choose.Sum

/-! A short-word algorithm for the displacement polynomial. Group repeated
levels before expanding. Its number of nested counters is independent of
the input length. In particular there is no loop over subsets of the blocks. -/
noncomputable section
namespace Close.Displacement
open Polynomial Finset Face.Kernel

theorem shift (d t : ℕ) (p : ℤ[X]) : cut t (X^d * p) = cut (t-d) p := by
  induction t with
  | zero => simp [cut]
  | succ t ih =>
    unfold cut at ih ⊢
    rw [sum_range_succ,ih,coeff_X_pow_mul']
    by_cases h : d ≤ t
    · rw [if_pos h, show t+1-d = t-d+1 by omega, sum_range_succ]
    · rw [if_neg h,add_zero,show t+1-d = t-d by omega]

theorem scalar (a : ℤ) (p : ℤ[X]) (t : ℕ) :
    cut t (C a * p) = a * cut t p := by simp only [cut,coeff_C_mul,mul_sum]

def weight (m i : ℕ) := (-1:ℤ)^i * (m.choose i : ℤ)

theorem polynomial (m d : ℕ) :
    (1-X^d : ℤ[X])^m =
      ∑ i : Fin (m+1), C (weight m i.val) * X^(d*i.val) := by
  rw [sub_eq_add_neg, add_comm, add_pow, ← Fin.sum_univ_eq_sum_range]
  apply sum_congr rfl
  intro i _
  rw [weight,map_mul,map_pow,map_neg,map_one,map_natCast,one_pow,mul_one, pow_mul]
  rw [show -(X^d : ℤ[X]) = (-1)*X^d by ring, mul_pow]
  ring

theorem expand (m d t : ℕ) (p : ℤ[X]) :
    cut t ((1-X^d)^m * p) =
      ∑ i : Fin (m+1), weight m i.val * cut (t-d*i.val) p := by
  rw [polynomial,sum_mul,cut_sum]
  exact sum_congr rfl fun i _ => by rw [mul_assoc,scalar,shift]

theorem constant (t : ℕ) : cut t 1 = if 0 < t then 1 else 0 := by
  by_cases h : 0 < t
  · have hc : (1 : ℤ[X]).natDegree < t := by simpa using h
    rw [cut_full hc,if_pos h]
    simp
  · rw [show t = 0 by omega]
    simp [cut]

variable {I A : Type} [Fintype I] [Fintype A] [DecidableEq A]

def count (p : I → A) (a : A) := ∑ i, if p i = a then (1:ℕ) else 0

theorem count_le (p : I → A) (a : A) : count p a ≤ Fintype.card I := by
  simpa [count,← sum_filter] using
    card_filter_le (univ : Finset I) (fun i => p i = a)

theorem regroup (v : A → ℤ[X]) (p : I → A) :
    (∏ i, v (p i)) = ∏ a, v a ^ count p a := by
  calc
    _ = ∏ i, ∏ a, (v a)^(if p i = a then (1:ℕ) else 0) := by
      apply prod_congr rfl
      intro i _
      rw [prod_eq_single (p i)]
      · simp
      · exact fun a _ h => by simp [Ne.symm h]
      · simp
    _ = _ := by
      rw [prod_comm]
      exact prod_congr rfl fun a _ => prod_pow_eq_pow_sum _ _ _

end Close.Displacement
