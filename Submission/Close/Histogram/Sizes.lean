import Submission.Close.Histogram.Entropy

/-! Exact finite size and concentration bounds for an arbitrary
legal site plan, with the cost of conditioning paid once. -/
noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 8192
set_option maxRecDepth 4096
set_option maxHeartbeats 1200000
open scoped Classical
namespace Close.Histogram
open Close.Physical Close.Physical.Nine Close.Space Finset
open Face.LogBounds Shape
namespace Part

variable {T I : Type} [Fintype I] (e : Part) (L : Nine.Plan T I) (t : T)

variable {n D A : ℕ} (hs : schedule L n) (hc : e.Integral L t)

def scale (n : ℕ) := (2:ℝ)^((e.slots L t : ℝ) - (n : ℝ)*e.loss)

theorem scale_pos (n : ℕ) : 0 < e.scale L t n := by unfold scale; positivity

include hs in
theorem factor {y : Profile I} (h : e.Matches L t y) :
    ((e.codes L t y).card : ℝ) = e.probability L t y * e.scale L t n := by
  rw [← Log.repr (Nat.cast_pos.mpr (e.codes_pos L t h)),e.log_codes L t h hs,
    Real.rpow_add (by norm_num),Log.repr (e.probability_pos L t h)] <;> rfl

include hs hc in
theorem pool_scale : e.scale L t n ≤ (overhead I : ℝ) * ((e.pool L t).card : ℝ) := by
  have u := mul_le_mul_of_nonneg_right (e.peak L t hc) (e.scale_pos L t n).le
  rw [one_mul,mul_assoc,sum_mul] at u
  rw [e.pool_card,Nat.cast_sum]
  apply u.trans
  apply le_of_eq
  exact congrArg ((overhead I : ℝ) * ·)
    (sum_congr rfl fun _ hy => (e.factor L t hs (mem_filter.mp hy).2).symm)

include hs hc in
theorem pool_size (hd : 0 < D)
    (h : bits ((overhead I : ℝ)*D) ≤ (e.slots L t : ℝ) - (n : ℝ)*e.loss) :
    D ≤ (e.pool L t).card := by
  have p : 0 < (overhead I : ℝ) := Nat.cast_pos.mpr overhead_pos
  have b : (overhead I : ℝ)*D ≤ e.scale L t n := by
    apply (Log.le_iff (mul_pos p (Nat.cast_pos.mpr hd)) (e.scale_pos L t n)).mp
    rw [scale,Log.rtwo]
    exact h
  exact Nat.cast_le.mp (le_of_mul_le_mul_left (b.trans (e.pool_scale L t hs hc)) p)

include hs hc in
theorem thin (ha : 0 < A) (h : bits ((overhead I : ℝ)*A) ≤ (n : ℝ)*e.entropy)
    {x : Bits I Plane} (hx : x ∈ e.pool L t) :
    ((e.pool L t).filter (fun u => profile u = profile x)).card * A ≤ (e.pool L t).card := by
  apply (Nat.mul_le_mul_right A (card_le_card (e.fiber_subset L t x))).trans
  have g := (e.good L t hx).1
  have p : 0 < (overhead I : ℝ) := Nat.cast_pos.mpr overhead_pos
  have f := e.probability_pos L t g
  have u : (overhead I : ℝ)*A * e.probability L t (profile x) ≤ 1 := by
    apply (Log.le_iff (mul_pos (mul_pos p (Nat.cast_pos.mpr ha)) f) zero_lt_one).mp
    rw [Log.mul (mul_pos p (Nat.cast_pos.mpr ha)) f,e.log_profile L t g hs,bits_one]
    linarith only [h]
  apply (Nat.cast_le (α := ℝ)).mp
  rw [Nat.cast_mul,e.factor L t hs g]
  apply le_of_mul_le_mul_left _ p
  calc
    _ = ((overhead I : ℝ)*A * e.probability L t (profile x)) * e.scale L t n := by ring
    _ ≤ 1 * e.scale L t n := mul_le_mul_of_nonneg_right u (e.scale_pos L t n).le
    _ ≤ _ := by rw [one_mul]; exact e.pool_scale L t hs hc

end Part
end Close.Histogram
