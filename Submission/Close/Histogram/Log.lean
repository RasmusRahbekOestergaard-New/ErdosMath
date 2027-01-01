import Submission.Face.LogBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! Bit length identities for positive real weights. -/
noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 8192
set_option maxRecDepth 4096
set_option maxHeartbeats 1200000
open scoped Classical
namespace Close.Log
open Face.LogBounds Finset

theorem denom : 0 < Real.log 2 := Real.log_pos (by norm_num)

theorem le_iff {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    bits x ≤ bits y ↔ x ≤ y :=
  (div_le_div_iff_of_pos_right denom).trans (Real.log_le_log_iff hx hy)

theorem lt_iff {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    bits x < bits y ↔ x < y :=
  (div_lt_div_iff_of_pos_right denom).trans (Real.log_lt_log_iff hx hy)

theorem pos {x : ℝ} (hx : 1 < x) : 0 < bits x :=
  div_pos (Real.log_pos hx) denom

theorem mul {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    bits (x * y) = bits x + bits y := by
  rw [bits,Real.log_mul hx.ne' hy.ne',add_div] <;> rfl

theorem div {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    bits (x / y) = bits x - bits y := by
  rw [bits,Real.log_div hx.ne' hy.ne',sub_div] <;> rfl

theorem power (x : ℝ) (k : ℕ) : bits (x^k) = k * bits x := by
  rw [bits,Real.log_pow,mul_div_assoc] <;> rfl

theorem two (k : ℕ) : bits ((2:ℝ)^k) = k := by
  rw [bits,Real.log_pow,mul_div_cancel_right₀ _ denom.ne']

theorem product {I : Type} [Fintype I] (f : I → ℝ) (h : ∀ i, 0 < f i) :
    bits (∏ i, f i) = ∑ i, bits (f i) := by
  rw [bits,Real.log_prod (fun i _ => (h i).ne')]
  simp only [bits,div_eq_mul_inv,Finset.sum_mul]

theorem rtwo (x : ℝ) : bits ((2:ℝ)^x) = x := by
  rw [bits,Real.log_rpow (by norm_num),mul_div_cancel_right₀ _ denom.ne']

theorem repr {y : ℝ} (hy : 0 < y) : (2:ℝ)^bits y = y := by
  have e := rtwo (bits y)
  exact le_antisymm ((le_iff (by positivity) hy).mp e.le)
    ((le_iff hy (by positivity)).mp e.ge)

end Close.Log
