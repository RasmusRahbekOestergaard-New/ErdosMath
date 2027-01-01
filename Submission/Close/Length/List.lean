import Submission.Close.Length.Rates
import Submission.Close.Cover.Program

/-! Bounds used by the first (position) projection. The four powers
of the bucket left by padding pay for multiplicative weights, the
row menu loss and the Hamming sum over the original list. -/
noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 8192
set_option maxRecDepth 4096
set_option maxHeartbeats 1200000
open scoped Classical
namespace Close.Outer
open Word3 Word3.Ram BOne.Arrays Close.Choose
open Close.Color Close.Outer.Tables Word3.Rank Finset
namespace Length


variable {p q d τ k r : ℕ} [Fact p.Prime]


theorem weight_large (hp : Wide p τ) (hq : 0 < q) (hd : 0 < d) :
    8 ≤ bucket p q d := by
  have u : 1 ≤ d * margin q := Nat.mul_pos hd (positive hq).2.1
  have v := Nat.pow_le_pow_right (Fact.out : p.Prime).pos u
  rw [pow_one] at v
  exact (show 8 ≤ 16 by decide).trans ((two hp).trans v)

theorem contact (hp : Wide p τ) (hq : 0 < q) (hk : 0 < k) (n : ℕ) :
    let d := depth p q k n
    bucket p q d^2 * 2^(d*full q) * (n * (digits τ q d + 1)) ≤ p^(d*full q) := by
  let d := depth p q k n
  have u : 2^(d*full q) ≤ bucket p q d :=
    (Nat.pow_le_pow_right (by decide : 0 < 2)
      (show d * full q ≤ digits τ q d from
        Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_right _ hp.size))).trans (bits hp q d)
  have v := (stage hp q d).2
  refine (Nat.mul_le_mul (Nat.mul_le_mul_left (bucket p q d^2) u)
    (Nat.mul_le_mul (Nat.le_add_right n 2) v)).trans ?_
  exact (show bucket p q d^2 * bucket p q d * ((n+2) * bucket p q d) =
    (n+2) * bucket p q d^4 by ring).le.trans (cells hq hk n)

theorem cover_start (hq : 0 < q) (hk : 0 < k) (n : ℕ) :
    n < bucket p q (depth p q k n)^rounds := by
  refine lt_of_lt_of_le (show n < n+2 by omega) ((ceiling (p := p) hq hk n).trans ?_)
  rw [bucket,← pow_mul,mul_assoc _ (margin q)]
  exact Nat.pow_le_pow_right (Fact.out : p.Prime).pos
    (Nat.mul_le_mul_left _ (by unfold keep margin rounds; omega))

theorem one_extra (hq : 0 < q) (hd : 0 < d) :
    p^(d*full q+1) ≤ room p q d := by
  apply Nat.pow_le_pow_right (Fact.out : p.Prime).pos
  have t : full q + 1 ≤ space q := by unfold full space; omega
  exact (show d * full q + 1 ≤ d * full q + d from Nat.add_le_add le_rfl hd).trans (by
    simpa only [mul_add,mul_one] using Nat.mul_le_mul_left d t)

theorem room_bound {X : Type} (n : X → ℕ) (hq : 0 < q) (hk : 0 < k) :
    Bound n (fun x => room p q (depth p q k (n x))) := by
  have a : Bound n (fun x => n x+2) := ⟨1,fun _ => (pow_one _).symm.le⟩
  have b : LogCount n (fun x => steps p q k (n x)) :=
    a.clog (stride_base (Fact.out : p.Prime).one_lt hq hk)
  exact ((b.right k).right (space q)).pow p

end Length
end Close.Outer
