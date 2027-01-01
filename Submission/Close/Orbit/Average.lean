import Submission.Close.Orbit.Compare

/-! Adapted from BOne.SevenRates for the old-side gap on
the plane. Integer sums include the new family multiplicities. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 2500000
namespace Close.Orbit
open Close.Physical Close.Physical.Nine Finset
open Shape
open Word3.Orbit
open scoped BigOperators

def rate (v p : Bool) (a : Shape) := (numerator v p a : ℝ) / denominator v p a

theorem rate_pos (v p : Bool) (a : Shape) : 0 < rate v p a :=
  div_pos (Nat.cast_pos.mpr (num_pos ..)) (Nat.cast_pos.mpr (den_pos ..))

def base (p : Bool) : ℝ := if p then 2 else 1/2
theorem base_pos (p : Bool) : 0 < base p := by cases p <;> norm_num [base]

theorem value_eq (p : Bool) (a b : Pattern) (r : Plane) :
    (value p (cross a b r) : ℝ) = (scale p : ℝ) * (base p)^cross a b r := by
  cases p
  · have e : value false (cross a b r) * 2^cross a b r = 64 :=
      Nat.div_mul_cancel (pow_dvd_pow 2 (six_bits _ _ _) : 2^cross a b r ∣ 2^6)
    have w : (value false (cross a b r):ℝ) * 2^cross a b r = 64 := by exact_mod_cast e
    rw [base,scale]
    simp only [Bool.false_eq_true,ite_false,Nat.cast_ofNat,div_pow,one_pow,←mul_div_assoc,
      mul_one]
    exact (eq_div_iff (by positivity)).mpr w
  · simp [value,scale,base]

theorem same_avg (p : Bool) (a : Pattern) :
    (𝔼 r : Plane, base p^cross a a r) = rate true p (kind a.1) := by
  have h : (∑ r, (value p (cross a a r):ℝ)) * (denominator true p (kind a.1):ℝ) =
      9 * (scale p:ℝ) * (numerator true p (kind a.1):ℝ) := by exact_mod_cast same p a
  simp_rw [value_eq,←mul_sum] at h
  rw [Fintype.expect_eq_sum_div_card,planes,rate]
  have hs : 0 < (scale p:ℝ) := by cases p <;>norm_num [scale]
  have hd : 0 < (denominator true p (kind a.1):ℝ) := Nat.cast_pos.mpr (den_pos ..)
  rw [div_eq_div_iff (by positivity) hd.ne']
  apply mul_left_cancel₀ hs.ne'
  push_cast
  linear_combination h

theorem changed_avg (p : Bool) (a : Pattern) (r : Plane) :
    (∑ b : Pattern, (per b.1:ℝ)*base p^cross a b r * (tilt p (kind b.1):ℝ)) =
       (units:ℝ) * rate false p (kind a.1) * (tilt p (kind a.1):ℝ) := by
  have h : (∑ b : Pattern, (per b.1:ℝ)*(value p (cross a b r):ℝ) * (tilt p (kind b.1):ℝ)) *
      (denominator false p (kind a.1):ℝ) =
      (units:ℝ) * scale p * (numerator false p (kind a.1):ℝ) * (tilt p (kind a.1):ℝ) := by
    exact_mod_cast changed p a r
  have e (b : Pattern) : (per b.1:ℝ)*(value p (cross a b r):ℝ)*(tilt p (kind b.1):ℝ) =
      (scale p:ℝ) * (per b.1 * base p^cross a b r * tilt p (kind b.1)) := by
    rw [value_eq]; ring
  simp_rw [e,←mul_sum] at h
  have hs : 0 < (scale p:ℝ) := by cases p <;>norm_num [scale]
  have hd : 0 < (denominator false p (kind a.1):ℝ) := Nat.cast_pos.mpr (den_pos ..)
  unfold rate
  rw [← mul_div_assoc,div_mul_eq_mul_div,eq_div_iff hd.ne']
  apply mul_left_cancel₀ hs.ne'
  linear_combination h

end Close.Orbit
