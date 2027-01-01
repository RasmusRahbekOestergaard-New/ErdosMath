import Submission.Close.Orbit.Gross

/-! The extra affine choices and the fixed-type event are paid
on the actual digit scale. This is where a stronger lower bound on
the prime is used. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 100000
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
open Filter

def Long (p : ℕ) := 10000000000000000 ≤ p.log2
theorem Long.wide (h : Long p) : Wide p :=
  (by decide : 1000000000000 ≤ 10000000000000000).trans h

def extra (p a : ℕ) :=
  (Placement.copies p a : ℝ)*6*conditioning p a

def mult (p : ℕ) := 2*10^18*Nat.clog 2 p

theorem mult_eq (p a : ℕ) : mult p*a = 2*span p a := by
  unfold mult span Close.Space.multiplicity
  ring

theorem poly_bound (p a : ℕ) :
    extra p a ≤ (((mult p*a+1)^208 : ℕ) : ℝ)*3072 := by
  have e : Fintype.card (Sites p a) ≤ 2*span p a := by
    unfold Sites; rw [boxes_card,span,← mul_assoc]
    exact Nat.mul_le_mul_right _ (by decide)
  have w : conditioning p a ≤ ((2*span p a+1 : ℕ):ℝ)^207 := by
    apply pow_le_pow_left₀ (by positivity)
    rw [Nat.cast_add,Nat.cast_one]
    exact add_le_add (Nat.cast_le.mpr e) le_rfl
  rw [extra,mult_eq,Nat.cast_pow]
  apply (mul_le_mul_of_nonneg_left w (by positivity)).trans_eq
  rw [Placement.copies,Nat.cast_mul,pow_succ _ 207]
  generalize (↑(2 * span p a + 1 : ℕ) : ℝ) = x
  norm_num only [Nat.cast_ofNat]; ring

theorem paid (p : ℕ) [Fact p.Prime] :
    ∀ᶠ a : ℕ in atTop, extra p a ≤ cost p a 100 := by
  have h := Expand.polynomial (mult p) 208 (by norm_num : (0:ℝ) < 3072)
    (mul_pos (show (0:ℝ) < 100 by norm_num) (Close.Histogram.Rates.base p))
  filter_upwards [h] with a ha
  apply (poly_bound p a).trans
  have pos : (0:ℝ) < cost p a 100 := Nat.cast_pos.mpr (pow_pos (Fact.out : p.Prime).pos _)
  apply (Log.le_iff (by positivity) pos).mp
  rw [Close.Histogram.Rates.price p a 100]
  simpa only [Nat.cast_ofNat] using ha

private theorem lower_aux (n : ℕ) (h : n ≤ p.log2) : 2^n ≤ p := (Nat.le_log2 (Fact.out : p.Prime).pos.ne').mp h
theorem round {z : ℕ} (hp : Long p) (hz : z ≤ 2000000000000000000) :
    2^(Nat.clog 2 p * (z*a)) ≤ cost p a (200+z) := by
  have b : 2^10000000000000000 ≤ p :=
    lower_aux _ hp
  have e : 2^(z*a) ≤ p^(200*a) := by
    apply le_trans _ (Nat.pow_le_pow_left b _)
    rw [← pow_mul,← mul_assoc]
    exact Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_right _ hz)
  rw [pow_mul,← product]
  apply (Nat.pow_le_pow_left (ceil_bound (Fact.out : p.Prime).one_lt) (z*a)).trans
  rw [mul_pow]
  exact Nat.mul_le_mul_right _ e

theorem absorb {z w : ℕ} {r : ℝ} {N : ℕ}
    (hp : Long p) (h : extra p a ≤ cost p a 100)
    (hz : z ≤ 2000000000000000000) (hr : r * 10^18 = (z : ℝ))
    (hw : 100+(200+z) ≤ w)
    (e : (N:ℝ) ≤ 6*conditioning p a*(2:ℝ)^((span p a : ℝ)*r)) :
    Placement.copies p a * N ≤ cost p a w := by
  have eq : (span p a : ℝ)*r = ((Nat.clog 2 p * (z*a) : ℕ):ℝ) := by
    rw [span_cast,bitRate,Nat.cast_mul,Nat.cast_mul,← hr]
    ring
  rw [eq,Real.rpow_natCast] at e
  have u : (2:ℝ)^(Nat.clog 2 p * (z*a)) ≤ (cost p a (200+z):ℝ) := by
    exact_mod_cast round (a := a) hp hz
  have high := show cost p a 100 * cost p a (200+z) ≤ cost p a w by
    rw [product]
    exact raise _ hw
  apply le_trans _ high
  apply (Nat.cast_le (α := ℝ)).mp
  rw [Nat.cast_mul,Nat.cast_mul]
  apply (mul_le_mul_of_nonneg_left e (Nat.cast_nonneg _)).trans
  simp only [← mul_assoc]
  rw [← mul_assoc] at u
  exact mul_le_mul h u (by positivity) (Nat.cast_nonneg _)

end Close.Orbit
