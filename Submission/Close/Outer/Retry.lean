import Submission.Close.Outer.Loss

/-! Each outstanding group initially has mass one. A group with an
uncancelled error keeps its mass. All other groups settle their true
signed answer. The argument permits arbitrary natural masses. -/
noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 8192
set_option maxRecDepth 4096
set_option maxHeartbeats 1200000
open scoped Classical
namespace Close.Outer
open Word3 Word3.Ram BOne.Arrays Close.Choose
open Close.Color Word3.Rank Finset
namespace Tables
open FilterRows

variable {p d n b c : ℕ} [Fact p.Prime] {H E : Type}
    [AddCommGroup H] [AddCommGroup E] [Fintype H] [Fintype E]

abbrev Mask (d : ℕ) (H E : Type) [Fintype H] [Fintype E] :=
  Fin (count H E d) → ℕ

def mass (w : Mask d H E) : ℕ := ∑ i, w i

namespace Ink
variable (u : Ink p d n H E) (s : ℕ) (w : Mask d H E)

def loss : FilterRows.Cost p n s :=
  fun r j => ∑ i, w i * u.error r j (key i)

theorem good_loss : Good (u.loss s w) := by
  intro r i
  unfold loss
  exact MeanBound.sum _ _ _ fun z _ => (u.shrink r i (key z)).scale (w z)

def chosen : Plan p n s := select (u.loss s w)

def pending (i : Fin (count H E d)) := u.error (u.chosen s w) s (key i)

def rest : Mask d H E := fun i => if u.pending s w i = 0 then 0 else w i

theorem paid_mass : mass (u.rest s w) ≤ u.loss s w (u.chosen s w) s := by
  unfold mass loss
  apply sum_le_sum
  intro i _
  change (if u.pending s w i = 0 then 0 else w i) ≤ w i * u.pending s w i
  split
  · exact Nat.zero_le _
  · exact Nat.le_mul_of_pos_right _ (Nat.pos_of_ne_zero (by assumption))

theorem initial_loss (r : Plan p n s) :
    u.loss s w r 0 ≤ mass w * (Fintype.card E ^ d * n) := by
  rw [mass,sum_mul,loss]
  exact sum_le_sum fun i _ => Nat.mul_le_mul_left _ (u.error_bound r 0 (key i))

theorem reduce {B : ℕ} (fit : B * 2^s * (Fintype.card E ^ d * n) ≤ p^s) :
    mass (u.rest s w) * B ≤ mass w := by
  have pos : 0 < p^s := pow_pos (Fact.out : p.Prime).pos _
  have h := FilterRows.bound (u.good_loss s w)
  have e : mass (u.rest s w) * p^s ≤ 2^s * (mass w * (Fintype.card E ^ d * n)) :=
    (Nat.mul_le_mul_right _ (u.paid_mass s w)).trans
      (h.trans (Nat.mul_le_mul_left _ (u.initial_loss s w _)))
  apply le_of_mul_le_mul_right _ pos
  calc
    _ = mass (u.rest s w) * p^s * B := by ring
    _ ≤ _ := Nat.mul_le_mul_right B e
    _ = mass w * (B * 2^s * (Fintype.card E ^ d * n)) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ fit

def result (i : Fin (count H E d)) := (w i : ℤ) * u.output i

def current := u.transform (project (u.chosen s w) s)

theorem settle (i : Fin (count H E d)) :
    (if (u.pending s w i : ℤ) = 0 then
      (w i : ℤ) * (u.current s w).output i else u.result (u.rest s w) i) =
      u.result w i := by
  by_cases h : u.pending s w i = 0
  · have e : (u.current s w).output i = u.output i :=
      u.correct (u.chosen s w) s (key i) h
    simp [h,e,result]
  · simp [h,result,rest]

end Ink
end Tables
end Close.Outer
