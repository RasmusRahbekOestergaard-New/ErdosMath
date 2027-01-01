import Submission.Close.Orbit.Axis

/-! Zero shift, same-tag shifts and different-tag shifts. For
the positive moment we can round up to 0.9. For the negative one
the tag exponent must be retained exactly. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 2500000
namespace Close.Orbit
open Close.Physical Close.Physical.Nine Finset
open Shape
open Word3.Orbit
open scoped BigOperators
open scoped Classical
open Close.Space Close.Assign.Place
set_option synthInstance.maxSize 8192
open Face.LogBounds Close.Histogram.Rates BOne.Flag

variable {p a k : ℕ} [Fact p.Prime]

def ceiling (b : Bool) : ℝ := if b then 9/10 else Face.Final.tag
def cap (p a : ℕ) (b : Bool) := (2:ℝ)^((span p a : ℝ)*ceiling b)
def conditioning (p a : ℕ) := ((Fintype.card (Sites p a):ℝ)+1)^207

theorem cap_pos (p a : ℕ) (b : Bool) : 0 < cap p a b := by unfold cap; positivity

theorem poly (p a : ℕ) : 1 ≤ conditioning p a :=
  one_le_pow₀ (le_add_of_nonneg_left (Nat.cast_nonneg _))

theorem margins (b : Bool) :
    Face.Final.tag ≤ ceiling b ∧
    Face.Final.low + Orbit.exponent true b ≤ ceiling b ∧
    Face.Final.tag + Face.Final.low + Orbit.exponent false b ≤ ceiling b := by
  obtain ⟨u,v,w,z⟩ := exponents
  cases b
  · rw [u,v]
    refine ⟨le_rfl,?_,?_⟩
    · change Face.Final.low + Face.Final.sameNeg ≤ Face.Final.tag
      linarith only [Face.Final.sameNeg_bound]
    · change Face.Final.tag + Face.Final.low + Face.Final.diffNeg ≤ Face.Final.tag
      linarith only [Face.Final.diffNeg_bound]
  · rw [w,z]
    have e := Face.Final.samePos_bound
    have f := Face.Final.diffPos_bound
    norm_num [ceiling,Face.Final.low,Face.Final.tag,Face.Final.active,Face.Final.missingCap] at e f ⊢
    constructor <;> linarith only [e,f]

theorem first (p a : ℕ) [Fact p.Prime] (b : Bool) :
    (Fintype.card (Tag p a) : ℝ) ≤ cap p a b := by
  apply (Log.le_iff (Nat.cast_pos.mpr Fintype.card_pos) (cap_pos p a b)).mp
  rw [cap,Log.rtwo]
  exact (tag_log p a).trans (mul_le_mul_of_nonneg_left (margins b).1 (Nat.cast_nonneg _))

theorem repeated (h : Close.Space.multiplicity p a = 216*k) (b : Bool) :
    (Fintype.card (Shift p a) : ℝ) * budget true b k ≤ cap p a b := by
  apply (Log.le_iff (mul_pos (Nat.cast_pos.mpr Fintype.card_pos) (budget_pos ..))
    (cap_pos p a b)).mp
  rw [Log.mul (Nat.cast_pos.mpr Fintype.card_pos) (budget_pos ..),actual_log h,cap,Log.rtwo]
  exact (add_le_add (shift_log p a) le_rfl).trans (by
    rw [← mul_add]
    exact mul_le_mul_of_nonneg_left (margins b).2.1 (Nat.cast_nonneg _))

theorem changed_group (h : Close.Space.multiplicity p a = 216*k) (b : Bool) :
    (Fintype.card (Tag p a) : ℝ) * Fintype.card (Shift p a) * budget false b k ≤ cap p a b := by
  have ht : (0:ℝ) < Fintype.card (Tag p a) := Nat.cast_pos.mpr Fintype.card_pos
  have hg : (0:ℝ) < Fintype.card (Shift p a) := Nat.cast_pos.mpr Fintype.card_pos
  apply (Log.le_iff (mul_pos (mul_pos ht hg) (budget_pos ..)) (cap_pos p a b)).mp
  rw [Log.mul (mul_pos ht hg) (budget_pos ..),Log.mul ht hg,actual_log h,cap,Log.rtwo]
  apply le_trans (add_le_add (add_le_add (tag_log p a) (shift_log p a)) le_rfl)
  rw [← mul_add,← mul_add]
  exact mul_le_mul_of_nonneg_left (margins b).2.2 (Nat.cast_nonneg _)

end Close.Orbit
