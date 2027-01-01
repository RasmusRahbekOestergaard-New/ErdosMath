import Submission.Close.Orbit.Group

/-! Convert the average price into a bound for the complete
alphabet, before adding the spare coordinate. -/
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

theorem invoice {T X G C H D B : ℝ} (ht : 0 < T) (hx : 0 < X) (h : G = T*X)
    (c : 1 ≤ C) (b : 0 < B) (u : T ≤ B) (v : G*H ≤ B) (w : T*G*D ≤ B) :
    2*((1/X + H)/T + C*D)*T*G ≤ 6*C*B := by
  have z : 0 ≤ C := zero_le_one.trans c
  have a : B ≤ C*B := by simpa only [one_mul] using mul_le_mul_of_nonneg_right c b.le
  calc
    _ = 2*(T + G*H + C*(T*G*D)) := by rw [h]; field_simp <;> ring
    _ ≤ 2*(C*B + C*B + C*B) := by
      exact mul_le_mul_of_nonneg_left
        (add_le_add (add_le_add (u.trans a) (v.trans a)) (mul_le_mul_of_nonneg_left w z))
        (by norm_num)
    _ = _ := by ring

abbrev Roll (p a k : ℕ) :=
  Seeds (Sites p a) (Axis p a) (Tag p a) k

def Good (D : Roll p a k) :=
  ∀ b, score D b ≤ 2*price (Sites p a) (Axis p a) (Tag p a) b k

theorem gross (h : Close.Space.multiplicity p a = 216*k) {D : Roll p a k} (u : Good D) (b : Bool) :
    score D b * Fintype.card (Tag p a) * Fintype.card (Shift p a) ≤
      6 * conditioning p a * cap p a b := by
  have ht : (0:ℝ) < Fintype.card (Tag p a) := Nat.cast_pos.mpr Fintype.card_pos
  have hx : (0:ℝ) < Fintype.card (Tail (Axis p a)) := Nat.cast_pos.mpr Fintype.card_pos
  have f : (Fintype.card (Shift p a) : ℝ) =
      (Fintype.card (Tag p a) : ℝ) * Fintype.card (Tail (Axis p a)) := by
    exact_mod_cast size_eq p a
  exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (u b) ht.le)
    (Nat.cast_nonneg _)).trans (invoice ht hx f (poly p a) (cap_pos ..)
      (first p a b) (repeated h b) (changed_group h b))

theorem left_bound (h : Close.Space.multiplicity p a = 216*k) {D : Roll p a k} (u : Good D) :
    (holes (plan D) (action D (split p a)) : ℝ) ≤
      6 * conditioning p a * (2:ℝ)^((span p a : ℝ)*(9/10:ℝ)) := by
  rw [holes_eq]
  exact gross h u true

theorem right_bound (h : Close.Space.multiplicity p a = 216*k) {D : Roll p a k} (u : Good D) :
    (views (plan D) (action D (split p a)) : ℝ) ≤
      6 * conditioning p a * (2:ℝ)^((span p a : ℝ)*Face.Final.raw) := by
  rw [views_eq,← grid_bits,Real.rpow_add (by norm_num),Real.rpow_natCast]
  apply (mul_le_mul_of_nonneg_left (gross h u false) (by positivity)).trans_eq
  rw [cap,ceiling,if_neg (by decide : ¬false = true)]
  ring

end Close.Orbit
