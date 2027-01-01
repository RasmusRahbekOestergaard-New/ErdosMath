import Submission.Close.Cover.Buckets

/-! Exact identity for the contracted array. The field condition
implies the projected address equation by additivity. We retain
the field condition when applying the converse. -/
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
open FilterRows

variable {p n s b : ℕ} [Fact p.Prime]
    (x : Fin n → Dig p s) (r : Plan p s b) (j : ℕ)

namespace Bin
variable (target : Dig p s)

def passes (i j k : Fin n) := covers x r i j k ∧ x i+x j+x k = target

def value (e f g : ℕ) : ℤ :=
  ∑ i, ∑ j, ∑ k, if passes x r target i j k then
    (i.val:ℤ)^e * (j.val:ℤ)^f * (k.val:ℤ)^g else 0

def center := project r b target

def test (a v c : Dig p b) : ℤ :=
  if a+v+c = center r target ∧ name x r a + name x r v + name x r c = target then 1 else 0

def tensor (e f g : ℕ) : ℤ :=
  ∑ a, moment x r e a * ∑ v, moment x r f v * ∑ c, moment x r g c * test x r target a v c

theorem address_ok (i j k : Fin n) (h : x i+x j+x k = target) :
    loc x r i + loc x r j + loc x r k = center r target := by
  rw [center,← h,map_add,map_add]
  rfl

theorem lift (i j k : Fin n) (e f g : ℕ) :
    (weight x r e i:ℤ) * ((weight x r f j:ℤ) * ((weight x r g k:ℤ) *
      test x r target (loc x r i) (loc x r j) (loc x r k))) =
    if passes x r target i j k then (i.val:ℤ)^e * (j.val:ℤ)^f * (k.val:ℤ)^g else 0 := by
  by_cases a : clear x r i
  · by_cases d : clear x r j
    · by_cases h : clear x r k
      · have read := find x r
        by_cases v : x i+x j+x k = target
        · simp [weight,a,d,h,test,read i a,read j d,read k h,v,address_ok x r target i j k v,
            passes,covers,mul_assoc]
        · simp [weight,a,d,h,test,read i a,read j d,read k h,v,passes,covers]
      · simp [weight,h,passes,covers]
    · simp [weight,d,passes,covers]
  · simp [weight,a,passes,covers]

theorem exact_tensor (e f g : ℕ) : tensor x r target e f g = value x r target e f g := by
  unfold tensor value
  simp_rw [expand,mul_sum]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ =>
    sum_congr rfl fun k _ => lift x r target i j k e f g

def third (a : Dig p b) := center r target - a

theorem last (g : ℕ) (a v : Dig p b) :
    ∑ c, moment x r g c * test x r target a v c =
      if name x r a + name x r v = target - name x r (third r target (a+v))
      then moment x r g (third r target (a+v)) else 0 := by
  rw [sum_eq_single (third r target (a+v))]
  · have h : a+v+third r target (a+v) = center r target := by unfold third; abel
    simp only [test,eq_sub_iff_add_eq]
    simp [h,mul_ite]
  · intro c _ ne
    have e : a+v+c ≠ center r target := fun h => ne (eq_sub_of_add_eq (by rw [add_comm]; exact h))
    simp [test,e]
  · simp

end Bin
end Cover
end Close.Outer
