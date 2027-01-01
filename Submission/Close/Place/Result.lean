import Submission.Close.Place.Raw
import Submission.Close.Histogram.Screen

/-! Coverage, histogram savings and residual collisions are
discharged for the concrete dimensions. Only two raw mask sums
remain before choosing the flag. -/
noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 8192
set_option maxRecDepth 4096
set_option maxHeartbeats 100000
open scoped Classical
namespace Close.Placement
open Close.Physical Close.Physical.Nine Close.Space Close.Output Close.Assign Close.Assign.Place
open Close.Histogram Close.Histogram.Rates Close.Tensor.Transform BOne.Flag Finset

variable {p a : ℕ} [Fact p.Prime]
variable (L : Layout p a) (μ : Action p a) (q : Maps p a) (d : Spare p a → Points p a)

def motion := lift (Spare p a) μ

def realize : Design (Tags p a) p a where
  order := ⟨fun t => L.arrange t.1,fun t => L.affine t.1⟩
  data := decoder L.plan q d

theorem plane : (realize L q d).plane (motion μ) = board L.plan μ q d := rfl

structure Bills : Prop where
  left : copies p a * holes L.plan μ ≤ cost p a 920000000000000000
  right : copies p a * views L.plan μ ≤ cost p a 1870360948910000000

theorem mark (hp : Wide p) (hs : Enough p a) :
    ∃ (q : Maps p a) (d : Spare p a → Points p a), Complete L.plan μ q d :=
  construct L.plan μ ((by decide : 10 ≤ 1000000000000).trans (field_le hp))
    (supply L hs) (address_bound p a) (ZMod.card _)

include q d in
theorem scan (b : Bills L μ) :
    Fintype.card (Word (Tags p a) (Sites p a) Plane) ≤ cost p a 1870360948910000000 := by
  have e := Screen.scan (board L.plan μ q d) (motion μ)
  erw [motion,view_sum L.plan μ q d] at e; rw [show Fintype.card (Spare p a) = copies p a from ZMod.card _] at e
  exact e.trans b.right

theorem residual_bound (hp : Wide p) (ha : 0 < a) (b : Bills L μ)
    (h : Complete L.plan μ q d) :
    Screen.count (board L.plan μ q d) (motion μ) ≤ cost p a 1800000000000000000 := by
  have g : Fintype.card (Shift p a) ≤ cost p a 376826833937000000 := by
    unfold Shift Grid; rw [Fintype.card_fun,Fintype.card_fin]
    exact many_upper p a height
  have f : 8 ≤ cost p a 1 := by
    rw [cost,one_mul]
    apply le_trans (b := p) (le_trans (by decide) (field_le hp))
    simpa only [pow_one] using Nat.pow_le_pow_right (Fact.out : p.Prime).pos (show 1 ≤ a from ha)
  have e := h.natCost
  rw [keys_residual,Nat.card_eq_fintype_card] at e
  apply Nat.le_of_mul_le_mul_left _ (show 0 < cost p a 637045938000000000 from
    pow_pos (Fact.out : p.Prime).pos _)
  apply e.trans
  apply le_trans (Nat.mul_le_mul (Nat.mul_le_mul f g) (scan L μ q d b))
  rw [product,product,product]
  exact raise a (by decide)

theorem physical (hp : Wide p) (ha : 0 < a) (b : Bills L μ)
    (h : Complete L.plan μ q d) :
    (realize L q d).Counts (motion μ) boundary := by
  apply Design.from_counts _ _ hp ha
  · erw [plane,Flags.raw_holes,h.zero,add_zero,motion,hole_sum L.plan μ q d,show Fintype.card (Spare p a) = copies p a from ZMod.card _]
    exact b.left
  · erw [plane,Flags.raw_views,h.zero,add_zero,motion,view_sum L.plan μ q d,show Fintype.card (Spare p a) = copies p a from ZMod.card _]
    exact b.right
  · rw [plane]
    exact residual_bound L μ q d hp ha b h

theorem build (hp : Wide p) (ha : 0 < a) (hs : Enough p a) (b : Bills L μ) :
    ∃ v : Design (Tags p a) p a, v.Counts (motion μ) boundary := by
  obtain ⟨z,r,h⟩ := mark L μ hp hs
  exact ⟨realize L z r,physical L μ z r hp ha b h⟩

end Close.Placement
