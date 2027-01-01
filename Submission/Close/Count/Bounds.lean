import Submission.Close.Count.Local

/-! Apply the local estimates through the two sequential integer
divisions in the selector. The floors can only decrease the work. -/
noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 8192
set_option maxRecDepth 4096
set_option maxHeartbeats 1200000
open scoped Classical
namespace Close.Count
open Close.Color Close.Join Close.Join.Sheet Close.Choose Close.Score
open Finset BOne.Mixed
open Close.Choose.Coordinates

variable {H E U W D : Type} {F V : D → Type} {l J d : ℕ}
    [AddCommGroup H] [AddCommGroup E] [AddCommGroup U] [AddCommGroup W]
    [Fintype H] [Fintype E] [Fintype U] [Fintype W]
    [Fintype D] [∀ t, Fintype (F t)] [∀ t, Fintype (V t)]
    (S : Sheet l J H E U D F V)

variable {p a b g y B : ℕ} (h : Expenses S p a b g y B) (hy : 0 < y) (hp : 0 < p)

include h hy in
theorem directories (W : Type) [Fintype W] (d : ℕ) :
    starts S W (g*d) d ≤ B^d * (depth H E U W F d + 3) := by
  have scan := Nat.pow_le_pow_left h.directory d
  have left := charge S _ hy h.build d
  have right := charge S _ hy h.read d
  simp only [one_pow,mul_one] at left right
  rw [starts_eq]
  exact (Nat.add_le_add scan (Nat.add_le_add (Nat.mul_le_mul_right _ left) right)).trans_eq
    (by ring)

include h hy hp in
theorem expand_bound (d : ℕ) :
    Fintype.card E^d * rightLimit S (g*d) p a d ≤ B^d := by
  have e := charge S _ hy h.expand d
  rw [mul_pow,← pow_mul (6:ℕ),← pow_mul p,mul_comm a d] at e
  unfold rightLimit
  rw [initialY]
  refine Nat.le_of_mul_le_mul_right ?_ (pow_pos hp (d*a))
  rw [mul_assoc]
  refine le_trans (Nat.mul_le_mul_left _ (Nat.div_mul_le_self _ _)) ?_
  apply le_trans _ e
  exact le_of_eq (by ring)

include h hy hp in
theorem near_bound (d : ℕ) : sameLimit S (g*d) p a d ≤ B^d := by
  have e := charge S _ hy h.same d
  rw [mul_pow,← pow_mul (6:ℕ),← pow_mul p,mul_comm a d] at e
  unfold sameLimit
  rw [initial_near]
  refine Nat.le_of_mul_le_mul_right ?_ (pow_pos hp (d*a))
  apply le_trans (Nat.div_mul_le_self _ _)
  apply le_trans _ e
  exact le_of_eq (by ring)

theorem divide_twice {x i j m n B : ℕ} (hi : 0 < i) (hj : 0 < j)
    (e : n*m*x ≤ B*(i*j)) : n*(m*x/i)/j ≤ B := by
  refine Nat.le_of_mul_le_mul_right ?_ hj
  apply le_trans (Nat.div_mul_le_self _ _)
  refine Nat.le_of_mul_le_mul_right ?_ hi
  rw [mul_assoc]
  apply le_trans (Nat.mul_le_mul_left _ (Nat.div_mul_le_self _ _))
  rw [← mul_assoc]
  exact e.trans_eq (by ring)

include h hy hp in
theorem cross_bound (d : ℕ) : crossLimit S (g*d) p a b d ≤ B^d := by
  have e := charge S _ hy h.cross d
  rw [mul_pow,mul_pow,mul_pow,← pow_mul (6:ℕ),← pow_mul (2:ℕ),
    ← pow_mul (p^2),← pow_mul p b,mul_comm a d,mul_comm b d] at e
  refine divide_twice (pow_pos (pow_pos hp 2) (d*a)) (pow_pos hp (d*b)) ?_
  refine (Nat.mul_le_mul_left _ (initial_cross S (g*d) d)).trans ?_
  apply le_trans _ e
  exact le_of_eq (by ring)

include h hy hp in
theorem work (W : Type) [Fintype W] (d : ℕ) :
    Coordinates.limit S (g*d) W p a b d ≤ B^d * (depth H E U W F d + 6) :=
  (Nat.add_le_add (Nat.add_le_add (directories S h hy W d) (expand_bound S h hy hp d))
     (Nat.add_le_add (near_bound S h hy hp d) (cross_bound S h hy hp d))).trans_eq (by ring)

end Close.Count
