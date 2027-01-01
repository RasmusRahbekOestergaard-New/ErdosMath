import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.NormNum.Abs
import Mathlib.Tactic.NormNum.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Small certificates for base-two logarithms of positive rationals.
All transcendental reasoning is isolated in two lemmas, so the concrete
certificates need only exact rational arithmetic. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 4200000
set_option maxRecDepth 5200
namespace Face.LogBounds

def bits (x : ℝ) : ℝ := Real.log x / Real.log 2
def center : ℝ := 0.69314718055994531
def radius : ℝ := 0.00000000000000001
def eps : ℝ := 0.00000000000001

theorem ln_two : |Real.log 2 - center| ≤ radius := by
  have h := Real.sum_range_sub_log_div_le (x := (1:ℝ)/3) (by norm_num) 18
  rw [show ((1:ℝ)+1/3)/(1-1/3) = 2 by norm_num] at h
  have hl := abs_le.mp h
  norm_num [Finset.sum_range_succ] at hl
  unfold center radius
  rw [abs_le]
  constructor <;> linarith only [hl.1,hl.2]

theorem coarse : 0.69 ≤ Real.log 2 := by
  have h := (abs_le.mp ln_two).1
  unfold center radius at h
  linarith only [h]

def series (t : ℝ) : ℝ :=
  ∑ i ∈ Finset.range 10, t ^ (2*i+1) / (2*i+1)
def error (t : ℝ) : ℝ := |t| ^ 21 / (1-t^2)

def Near (x c : ℝ) : Prop := c-eps ≤ bits x ∧ bits x ≤ c+eps

/-- Binary range reduction. The witness k is a signed integral exponent.
For the instances below |t| is at most 0.172. -/
theorem certify {x c : ℝ} (k : ℤ) (t : ℝ)
    (ht : |t| < 1)
    (hx : x = 2^k * ((1+t)/(1-t)))
    (harith : |2*series t - (c-(k:ℝ))*center| + 2*error t + |c-(k:ℝ)| * radius ≤
      0.69 * eps) : Near x c := by
  have h₁ : 0 < 1+t := by linarith only [(abs_lt.mp ht).1]
  have h₂ : 0 < 1-t := by linarith only [(abs_lt.mp ht).2]
  have he : Real.log x = (k:ℝ)*Real.log 2 + Real.log ((1+t)/(1-t)) := by
    rw [hx,Real.log_mul (by positivity) (div_pos h₁ h₂).ne',Real.log_zpow]
  have hs : |1/2 * Real.log ((1+t)/(1-t)) - series t| ≤ error t :=
    Real.sum_range_sub_log_div_le ht 10
  have ha := abs_le.mp hs
  have hb := abs_le.mp (show |(c-(k:ℝ))*(Real.log 2-center)| ≤ |c-(k:ℝ)| * radius by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left ln_two (abs_nonneg _))
  have hc := abs_le.mp (le_refl |2*series t - (c-(k:ℝ))*center|)
  have hd := mul_le_mul_of_nonneg_right coarse (show 0 ≤ eps by norm_num [eps])
  have hp : 0 < Real.log 2 := Real.log_pos (by norm_num)
  unfold Near bits
  rw [le_div_iff₀ hp,div_le_iff₀ hp]
  constructor <;> linarith only [he,harith,ha.1,ha.2,hb.1,hb.2,hc.1,hc.2,hd]

theorem bits_one : bits 1 = 0 := by simp [bits]

end Face.LogBounds
