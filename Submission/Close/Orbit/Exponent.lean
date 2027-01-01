import Submission.Close.Orbit.Average
import Submission.Close.Histogram.Log
import Submission.Face.Moments

/-! Reconcile the computed entries with the logarithmic moment
bounds. Only four frequencies contribute to the product. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 2500000
namespace Close.Orbit
open Close.Physical Close.Physical.Nine Finset
open Shape
open Word3.Orbit
open scoped BigOperators
open Face.LogBounds

def budget (v p : Bool) (k : ℕ) :=
  ∏ a : Pattern, (rate v p (kind a.1))^counts k a

def mass (f : Shape → ℝ) :=
  Face.Final.mass (f one) (f three) (f five) (f six)

def exponent (v p : Bool) := mass (fun s => bits (rate v p s))

theorem budget_pos (v p : Bool) (k : ℕ) : 0 < budget v p k :=
  prod_pos fun _ _ => pow_pos (rate_pos ..) _

theorem weighted (k : ℕ) (s : Shape) :
    ∑ a : Pattern with kind a.1 = s, counts k a = sites s * (216*k) := by
  rw [sum_filter,counts_sum k s]
where
  counts_sum (k : ℕ) (s : Shape) :
      ∑ a : Pattern, (if kind a.1 = s then counts k a else 0) = sites s * (216*k) := by
    rw [← mul_assoc,← amount,sum_mul]
    exact sum_congr rfl fun i _ => by by_cases h : kind i.1 = s <;> simp [counts,h]

theorem collect (f : Shape → ℝ) (k : ℕ) :
    ∑ a : Pattern, (counts k a : ℝ)*f (kind a.1) =
      ((10:ℝ)^12 * (216*k))*mass f := by
  have e (s : Shape) :
      ∑ a : Pattern with kind a.1 = s, (counts k a : ℝ)*f (kind a.1) =
        ((sites s * (216*k) : ℕ) : ℝ)*f s := by
    rw [← weighted, Nat.cast_sum,sum_mul]
    exact sum_congr rfl fun _ h => by rw [(mem_filter.mp h).2]
  have u : (univ : Finset Shape) = {one,three,five,six} := by
    ext i
    cases i <;> simp
  rw [← sum_fiberwise univ (fun a : Pattern => kind a.1)
    (fun a => (counts k a : ℝ)*f (kind a.1))]
  simp_rw [e]
  rw [u,sum_insert (by decide),sum_insert (by decide),sum_insert (by decide),sum_singleton]
  norm_num [mass,Face.Final.mass,Face.Final.m1,Face.Final.m3,Face.Final.m5,
    Face.Final.m6,sites]
  <;> ring

theorem logarithm (v p : Bool) (k : ℕ) :
    bits (budget v p k) = (10^12 * (216*(k:ℝ))) * exponent v p := by
  unfold budget
  rw [Log.product _ (fun _ => pow_pos (rate_pos ..) _)]
  simp_rw [Log.power]
  exact collect (fun s => bits (rate v p s)) k

open Face.Final in
theorem exponents :
    exponent true false = sameNeg ∧ exponent false false = diffNeg ∧
    exponent true true = samePos ∧ exponent false true = diffPos := by
  norm_num [exponent,Close.Orbit.mass,sameNeg,diffNeg,samePos,diffPos,rate,
    numerator,denominator,family,negativeFactor,positiveFactor,totalMass,
    sameFactor,Face.Final.mass,x1,x3,x5,x6,m1,m3,m5,m6]

end Close.Orbit
