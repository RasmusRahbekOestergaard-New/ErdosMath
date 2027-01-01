import Mathlib.Algebra.Ring.Int.Defs
import Mathlib.Algebra.Group.Prod
import Mathlib.Algebra.Group.Hom.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Abel

/-! The two shifted colors and the single join in Row.md. In particular,
equality of two position sums is weaker than equality of the full points. -/

noncomputable section
set_option autoImplicit false
open scoped Classical
namespace Face.Rows

variable {Z U W : Type*} [AddCommGroup Z] [AddCommGroup U] [AddCommGroup W]

theorem tail_test (S : Z →+ W) (x y z : Z) (a b d : W) :
    (a + S x) + (b + S y) = d + S z ↔ S (x+y-z) = d-a-b := by
  have he : ((a + S x) + (b + S y)) - (d + S z) =
      S (x+y-z) - (d-a-b) := by
    rw [map_sub,map_add]
    abel
  rw [← sub_eq_zero,he,sub_eq_zero]

theorem same_sum (S : Z →+ W) {x y z : Z} (h : x+y = z) (a b d : W) :
    (a + S x) + (b + S y) = d + S z ↔ a+b = d := by
  subst z
  rw [map_add,add_add_add_comm,add_left_inj]

theorem front_sum (T : Z →+ U) (offset : U) {x y z : Z} (h : x+y = z) (a b d : U) :
    (a + T x) + (b + T y + offset) = d + T z + offset ↔ a+b = d := by
  rw [← add_assoc,add_left_inj]
  exact same_sum T h a b d

theorem split_key {G : Type*} [AddCommGroup G] (x y l v : G) :
    x-l = v-y ↔ x+y = l+v := by
  have he : (x-l)-(v-y) = (x+y)-(l+v) := by abel
  rw [← sub_eq_zero,he,sub_eq_zero]

structure Table (Z U W : Type*) [AddCommGroup Z] [AddCommGroup U] [AddCommGroup W] where
  F : Z → U
  G : Z → U
  D : Z → U
  FW : Z → W
  GW : Z → W
  DW : Z → W
  a : Z → ℤ
  b : Z → ℤ
  T : Z →+ U
  offset : U
  S : Z →+ W

namespace Table
variable (L : Table Z U W)

def leftU (x : Z) := L.F x + L.T x
def rightU (y : Z) := L.G y + L.T y + L.offset
def targetU (z : Z) := L.D z + L.T z + L.offset
def leftW (x : Z) := L.FW x + L.S x
def rightW (y : Z) := L.GW y + L.S y
def targetW (z : Z) := L.DW z + L.S z

def pass (z x y : Z) (u : U) : Prop :=
  L.leftU x + L.rightU y = u ∧ L.leftW x + L.rightW y = L.targetW z

def original (z x y : Z) : Prop :=
  L.F x + L.G y = L.D z ∧ L.FW x + L.GW y = L.DW z

theorem origin {x y z : Z} (h : x+y=z) :
    L.pass z x y (L.targetU z) ↔ L.original z x y :=
  and_congr (front_sum L.T L.offset h _ _ _) (same_sum L.S h _ _ _)

theorem shifted_pass (z x y : Z) (u : U) :
    L.pass z x y u ↔ L.leftU x + L.rightU y = u ∧
      L.S (x+y-z) = L.DW z - L.FW x - L.GW y :=
  and_congr Iff.rfl (tail_test L.S x y z _ _ _)

/-- A shift cannot remove an equal-position match. No condition on the
front label or on the high position of the right input is required. -/
theorem same_position {x y z : Z} (h : x+y=z) (u : U) :
    L.pass z x y u ↔ L.leftU x + L.rightU y = u ∧ L.FW x + L.GW y = L.DW z :=
  and_congr Iff.rfl (same_sum L.S h _ _ _)

def leftKey (x : Z) (l : Z × U) : (Z × U) × W :=
  ((x,L.leftU x) - l, L.leftW x)

def rightKey (z y : Z) (v : Z × U) : (Z × U) × W :=
  (v - (y,L.rightU y), L.targetW z - L.rightW y)

/-- For a fixed displacement and tag, l is the missing-string term and
v is the view term. Their sum is the supplier row. -/
theorem join_iff (z x y : Z) (l v : Z × U) :
    L.leftKey x l = L.rightKey z y v ↔
      x+y = (l+v).1 ∧ L.pass z x y (l+v).2 := by
  unfold leftKey rightKey
  rw [Prod.mk.injEq, split_key, eq_sub_iff_add_eq]
  rw [Prod.ext_iff]
  exact and_assoc

/-- Local summation over displacements can be done before multiplying the
blocks. Global data are allowed to depend on the entire vector of indices. -/
theorem bundle {I J : Type*} [Fintype I] [Fintype J] [DecidableEq I]
    (w : I → J → ℤ) (g : ℤ) :
    g * (∏ i, ∑ j, w i j) = ∑ d : I → J, g * ∏ i, w i (d i) := by
  rw [Fintype.prod_sum (κ := fun _ : I => J) w,Finset.mul_sum]

end Table
end Face.Rows
