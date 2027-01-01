import Submission.Close.Cover.Render

/-! The Vandermonde square is a nonnegative integer test of pairwise
distinct *positions*. Its ordered monomial expansion has 36 terms.
Coefficients and exponents are constants of the compiled program. -/
noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 8192
set_option maxRecDepth 4096
set_option maxHeartbeats 1200000
open scoped Classical
namespace Close.Outer
open Word3 Word3.Ram BOne.Arrays Close.Choose
open Close.Outer.Tables Word3.Rank Finset
namespace Cover

namespace Distinct

abbrev Product := Fin 6 × Fin 6

def degree (a : Fin 6) : ℕ × ℕ × ℕ :=
  match a.val with
  | 0 => (2,1,0)
  | 1 => (2,0,1)
  | 2 => (0,2,1)
  | 3 => (1,2,0)
  | 4 => (1,0,2)
  | _ => (0,1,2)

def sign (i : Fin 6) : ℤ := if i.val % 2 = 0 then 1 else -1

def a (v : Product) := (degree v.1).1 + (degree v.2).1
def b (v : Product) := (degree v.1).2.1 + (degree v.2).2.1
def c (v : Product) := (degree v.1).2.2 + (degree v.2).2.2
def coeff (v : Product) := sign v.1 * sign v.2

def term (x y z : ℤ) (i : Fin 6) :=
  sign i * (x^(degree i).1 * y^(degree i).2.1 * z^(degree i).2.2)

def square (x y z : ℤ) := ((x-y)*(x-z)*(y-z))^2

theorem determinant (x y z : ℤ) :
    ∑ i : Fin 6, term x y z i = (x-y)*(x-z)*(y-z) := by
  norm_num [Fin.sum_univ_succ,term,sign,degree]
  <;> ring

theorem expansion (x y z : ℤ) :
    ∑ v : Product, coeff v * (x^a v * y^b v * z^c v) = square x y z := by
  rw [square,← determinant,pow_two,sum_mul,Fintype.sum_prod_type]
  apply sum_congr rfl
  intro i _
  rw [mul_sum]
  apply sum_congr rfl
  intro j _
  simp only [a,b,c,term,coeff,pow_add]
  ring

theorem test {n : ℕ} (i j k : Fin n) :
    0 < square i.val j.val k.val ↔ i ≠ j ∧ j ≠ k ∧ i ≠ k := by
  simp only [square,sq_pos_iff,mul_ne_zero_iff,sub_ne_zero,ne_eq,Int.natCast_inj,Fin.val_inj]
  tauto

end Distinct

theorem exists_pos {A : Type} [Fintype A] {v : A → ℤ} (h : ∀ i, 0 ≤ v i) :
    0 < ∑ i, v i ↔ ∃ i, 0 < v i := by
  rw [sum_pos_iff_of_nonneg (fun i _ => h i)]
  simp

end Cover
end Close.Outer
