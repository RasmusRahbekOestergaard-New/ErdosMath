import Submission.Face.Layers
import Mathlib.Data.Nat.Choose.Bounds

/-! Exact evaluation of a signed layer. Clearing one factor of 1-X
telescopes the whole strict cutoff to one binomial coefficient.
There is no need for a table of subset sums or for factorials. -/
namespace Close.Signs
open Face.Kernel Polynomial Finset

variable {I : Type} [Fintype I] {J : ℕ}

def indicator (i : Fin J) := if i.val = 0 then 0 else 1
def nonzero (f : I → Fin J) := ∑ i, indicator (f i)

theorem factor (f : I → Fin J) :
    (∏ i, D J (f i).val) = X^(baseDegree f) * (1-X : ℤ[X])^(nonzero f) := by
  calc
    _ = ∏ i, (X^(J-(f i).val-1) * (1-X : ℤ[X])^(indicator (f i))) := by
      apply prod_congr rfl
      intro i _
      rw [D_eq (f i).isLt]
      by_cases h : (f i).val = 0 <;> simp [h,indicator]
    _ = _ := by rw [prod_mul_distrib,prod_pow_eq_pow_sum,prod_pow_eq_pow_sum]; rfl

theorem telescope (p : ℤ[X]) (n : ℕ) : cut (n+1) (p*(1-X)) = p.coeff n := by
  induction n with
  | zero => simp [cut,mul_sub,coeff_mul_X_zero]
  | succ n ih =>
    rw [cut,sum_range_succ]
    unfold cut at ih
    rw [ih,mul_sub,mul_one,coeff_sub,coeff_mul_X]
    abel

theorem coefficient (m k : ℕ) :
    ((1-X : ℤ[X])^m).coeff k = (-1:ℤ)^k * (m.choose k : ℤ) := by
  induction m generalizing k with
  | zero =>
    cases k with
    | zero => simp
    | succ k => simp [coeff_one, Nat.choose_eq_zero_of_lt (Nat.succ_pos k)]
  | succ m ih =>
    rw [pow_succ,mul_sub,mul_one,coeff_sub]
    cases k with
    | zero => rw [coeff_mul_X_zero, ih]; simp
    | succ k =>
      rw [coeff_mul_X,ih,ih,Nat.choose_succ_succ,Nat.cast_add,pow_succ]
      ring

def signed (m g t : ℕ) : ℤ :=
  if g < t then
    if m = 0 then 1 else (-1:ℤ)^(t-1-g) * ((m-1).choose (t-1-g) : ℤ)
  else 0

theorem exact_cut (m g t : ℕ) :
    cut t (X^g * (1-X : ℤ[X])^m) = signed m g t := by
  unfold signed
  by_cases h : g < t
  · rw [if_pos h]
    cases m with
    | zero =>
      rw [if_pos rfl,pow_zero,mul_one]
      have ht : (X^g : ℤ[X]).natDegree < t := by simpa using h
      rw [cut_full ht]
      simp
    | succ m =>
      cases t with
      | zero => omega
      | succ n =>
        rw [if_neg (Nat.succ_ne_zero m),pow_succ,← mul_assoc,telescope,coeff_X_pow_mul',
          if_pos (by omega),coefficient]
        simp
  · rw [if_neg h,cut_small (le_of_not_gt h)]

theorem layer (t : ℕ) (f : I → Fin J) :
    B t f = signed (nonzero f) (baseDegree f) t := by rw [B,factor,exact_cut]

theorem size (m g t : ℕ) : (signed m g t).natAbs ≤ 2^m := by
  unfold signed
  split
  · split
    · have hp : 1 ≤ 2^m := Nat.pow_pos (by decide)
      simpa using hp
    · simpa [Int.natAbs_mul,Int.natAbs_pow] using
        (Nat.choose_le_two_pow (m-1) (t-1-g)).trans
          (Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.sub_le m 1))
  · simp

end Close.Signs
