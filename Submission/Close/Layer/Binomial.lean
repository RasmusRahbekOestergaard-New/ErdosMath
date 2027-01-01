import Submission.Close.Layer.Signs
import Submission.Word3.Series

namespace Close.Signs
open Word3.Ram Word3.Ram.Counter

theorem choose_step (m j : ℕ) :
    m.choose j * (m-j) / (j+1) = m.choose (j+1) := by
  rw [← Nat.choose_succ_right_eq, Nat.mul_div_cancel _ (Nat.succ_pos _)]

theorem sign (k : ℕ) : (if k%2 = 0 then (1:ℤ) else -1) = (-1:ℤ)^k := by
  have h : (-1:ℤ)^k = (-1:ℤ)^(k%2) := by
    conv_lhs => rw [← Nat.mod_add_div k 2, pow_add,pow_mul]
    simp
  have h2 := Nat.mod_lt k (by decide : 0 < 2)
  rw [h]
  rcases (show k%2=0 ∨ k%2=1 by omega) with he | he <;> simp [he]

variable {X : Type} {C : Context X} {m k g t : X → ℕ}

/-- At index i, store the coefficient choose(m,k-i). The transient
numerator is bounded by 2^m*m. The quotient is always exact. -/
theorem choose_read (hm : Width C m) (hk : Width C k) :
    NatFast C (fun x => (m x).choose (k x)) := by
  let U := fun x j => (m x).choose (k x-j)
  let V := fun x j => (U x j:ℤ)
  obtain ⟨w,hw⟩ := hm.short.pow 2
  have hold : Held C.n k V := by
    refine Counter.Held.of_nat (U := U) w ?_
    exact fun x j _ => (Nat.choose_le_two_pow _ _).trans (hw x)
  have loop : NatFast C (fun x => U x 0) := by
    refine NatFast.fold (U := U) hk.read hk.short.tiny hold ?_ ?_
    · exact (NatFast.const _ 1).change (fun x => by simp [U])
    · intro a ha
      have ac : NatFast (env C k V a ha) (fun y => U y.1 (y.2.val+1)) := acc hold a ha
      have e := down C k V a ha
      have i := index hk.read.word V a ha
      have j := (e.nat hk.read).sub (i.add (NatFast.const _ 1))
      apply ((ac.mul ((e.nat hm.read).sub j)).div (j.add (NatFast.const _ 1))).change
      intro y
      unfold U
      rw [choose_step,show k y.1 - (y.2.val+1) + 1 = k y.1 - y.2.val by omega]
  simpa only [U,Nat.sub_zero] using loop

theorem sign_read (hk : NatFast C k) : Fast C (fun x => (-1:ℤ)^k x) := by
  have parity := (hk.mod (NatFast.const C 2) (fun _ => by decide)).eq (NatFast.const C 0)
  exact (Fast.ite (P := fun x => k x%2 = 0) parity (Fast.const C 1) (Fast.const C (-1))).change
    (fun x => sign (k x))

theorem signed_read (hm : Width C m) (hg : NatFast C g) (ht : Width C t) :
    Fast C (fun x => signed (m x) (g x) (t x)) := by
  have j := (ht.sub (NatFast.const _ 1)).sub hg
  have a := choose_read (hm.sub (NatFast.const _ 1)) j
  have b : Fast C (fun x => (-1:ℤ)^(t x-1-g x) * ((m x-1).choose (t x-1-g x):ℤ)) :=
    (sign_read j.read).mul a
  exact Fast.ite (P := fun x => g x < t x) (hg.lt ht.read)
    (Fast.ite (P := fun x => m x = 0) (hm.read.eq (NatFast.const _ 0)) (Fast.const C 1) b)
    (Fast.const C 0)

end Close.Signs
