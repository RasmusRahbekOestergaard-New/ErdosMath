import Submission.Close.Orbit.Transfer

/-! Split the exact displacement group of the flag construction.
The additive equivalence also transports uniform averaging. -/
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

def remaining := 334218606337
abbrev Axis (p a : ℕ) := Fin remaining × Fin (dimension p a)

def split (p a : ℕ) : Shift p a ≃+ Tag p a × Tail (Axis p a) where
  toEquiv :=
    (Equiv.arrowCongr
      (show Fin height ≃ Fin tags ⊕ Fin remaining from
        (finSumFinEquiv (m := tags) (n := remaining)).symm) (Equiv.refl (Strip p a))).trans
    ((Equiv.sumArrowEquivProdArrow (Fin tags) (Fin remaining) (Strip p a)).trans
      (Equiv.prodCongr (Equiv.refl _) (Equiv.curry _ _ _).symm))
  map_add' _ _ := rfl

theorem size_eq (p a : ℕ) :
    Fintype.card (Shift p a) = Fintype.card (Tag p a) * Fintype.card (Tail (Axis p a)) :=
  (Fintype.card_congr (split p a).toEquiv).trans (Fintype.card_prod _ _)

theorem grid_log (p a i : ℕ) [Fact p.Prime] :
    bits (Fintype.card (Grid (Strip p a) i) : ℝ) ≤
      (span p a : ℝ) * ((i:ℝ)/10^12) := by
  have b : Fintype.card (Grid (Strip p a) i) ≤
      2^(Nat.clog 2 p * (1000000*i*a)) := by
    unfold Grid; rw [Fintype.card_fun,Fintype.card_fin,pow_mul]
    exact (many_upper p a i).trans (Nat.pow_le_pow_left (Nat.le_pow_clog (by decide : 1 < 2) p) _)
  have h : (Fintype.card (Grid (Strip p a) i) : ℝ) ≤
      (2:ℝ)^(Nat.clog 2 p * (1000000*i*a)) := by exact_mod_cast b
  apply ((Log.le_iff (Nat.cast_pos.mpr Fintype.card_pos) (by positivity)).mpr h).trans_eq
  rw [Log.two,span,Close.Space.multiplicity]
  push_cast
  ring

theorem shift_log (p a : ℕ) [Fact p.Prime] :
    bits (Fintype.card (Shift p a) : ℝ) ≤ (span p a : ℝ)*Face.Final.low := by
  apply (grid_log p a height).trans_eq
  norm_num [height,Face.Final.low]

theorem tag_log (p a : ℕ) [Fact p.Prime] :
    bits (Fintype.card (Tag p a) : ℝ) ≤ (span p a : ℝ)*Face.Final.tag := by
  apply (grid_log p a tags).trans_eq
  norm_num [tags,Face.Final.tag]

theorem actual_log (h : Close.Space.multiplicity p a = 216*k) (v b : Bool) :
    bits (budget v b k) = (span p a : ℝ) * Orbit.exponent v b := by
  rw [logarithm,span,h]
  push_cast <;> norm_num

theorem actual_sites (h : Close.Space.multiplicity p a = 216*k) :
    Fintype.card (Sites p a) = units*k := by
  unfold Sites; rw [boxes_card,h,← mul_assoc] <;> rfl

theorem grid_bits (p a : ℕ) :
    (Fintype.card (Sites p a × Plane) : ℝ) + (span p a : ℝ)*Face.Final.tag =
      (span p a : ℝ)*Face.Final.raw := by
  unfold Sites; rw [Fintype.card_prod,planes,boxes_card]
  norm_num [span,Face.Final.tag,Face.Final.raw]
  <;> ring

end Close.Orbit
