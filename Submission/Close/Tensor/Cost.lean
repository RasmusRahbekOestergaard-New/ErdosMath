import Submission.Close.Tensor.Run
import Mathlib.Tactic.Linarith

namespace Close

/-- The complete overhead of translating a word instruction. -/
def rateFactor (L k : ℕ) := 2*L + 6*(2*k+1)^2 + 11*(2*k+1) + 42

theorem rate_bound (L n k : ℕ) :
    rate L (Words.digitLimit n k) ≤ rateFactor L k * (n.log2+1)^2 := by
  let b := n.log2 + 1
  let a := 2*k+1
  let f := Words.digitLimit n k
  have hp : 1 ≤ b := by unfold b; omega
  have hf : f ≤ a*b := by
    unfold f a b Words.digitLimit
    rw [Nat.add_mul, Nat.one_mul, Nat.mul_assoc, Nat.mul_left_comm k 2]
    omega
  have hsq : f^2 ≤ a^2*b^2 := by
    rw [← Nat.mul_pow]
    exact Nat.pow_le_pow_left hf 2
  have hb : b ≤ b^2 := by
    rw [pow_two]
    exact Nat.le_mul_of_pos_left _ hp
  have hl : f ≤ a*b^2 := hf.trans (Nat.mul_le_mul_left _ hb)
  have he : 2*L+42 ≤ (2*L+42)*b^2 := Nat.le_mul_of_pos_right _ (hp.trans hb)
  change 2*L + ((6*f+11)*f+2) + 40 ≤ (2*L + 6*a^2 + 11*a + 42) * b^2
  nlinarith only [hsq, hl, he]

namespace Dense
open Word3 Word3.Kron

variable {R : ℕ}

def factor (A B C : Mat R) (scale u v : ℕ) :=
  rateFactor (kernel A B C scale).size (exponent A B C scale u v) * (batchFactor R + 644) + 19

/-- A genuine official-instruction bound for loading, all three transforms,
the pointwise product, decoding and halting. -/
theorem elapsed_bound (A B C : Mat R) (scale u v d : ℕ) (hR : 1 < R) :
    elapsed A B C scale u v d ≤
      factor A B C scale u v * R^d * ((R^d).log2+1)^3 := by
  let N := R^d
  let b := N.log2 + 1
  let L := (kernel A B C scale).size
  let k := exponent A B C scale u v
  have hr : 0 < N := Nat.pow_pos (by omega : 0 < R)
  have hd : d ≤ N.log2 := (Nat.le_log2 hr.ne').2 (Nat.pow_le_pow_left hR d)
  have hb : 0 < b := Nat.succ_pos _
  have hclock : clock R d ≤ (batchFactor R + 644) * b * N := by
    apply (clock_bound hR d).trans
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.succ_le_succ hd))
  have h := Nat.mul_le_mul (rate_bound L N k) hclock
  have h19 : 19 ≤ 19 * (N*b^3) := Nat.le_mul_of_pos_right _ (Nat.mul_pos hr (Nat.pow_pos hb))
  change 15 + (rate L (Words.digitLimit N k) * clock R d + 0) + 4 ≤
    (rateFactor L k * (batchFactor R + 644) + 19) * N * b^3
  change rate L (Words.digitLimit N k) * clock R d ≤
    rateFactor L k * b^2 * ((batchFactor R + 644)*b*N) at h
  calc
    _ = rate L (Words.digitLimit N k) * clock R d + 19 := by omega
    _ ≤ rateFactor L k * b^2 * ((batchFactor R + 644)*b*N) + 19*(N*b^3) :=
      Nat.add_le_add h h19
    _ = _ := by ring

end Dense
end Close
