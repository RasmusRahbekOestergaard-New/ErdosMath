import Submission.Close.Select.Rows

/-! Retain all input colors as received. Introduce one new homogeneous
front map and one new linear tail map. The old color triples do not
have to come from unshifted inputs. -/
noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 8192
set_option maxRecDepth 4096
set_option maxHeartbeats 1200000
open scoped Classical
namespace Close.Choose
open Close.Color Close.Join Close.Join.Sheet Close.Score Word3 Word3.Rank Finset
open Face.Rows Face.Rows.Table
namespace Coordinates

variable {p d h a b : ℕ} [Fact p.Prime] {H E U W : Type}
    [AddCommGroup H] [AddCommGroup E] [AddCommGroup U] [AddCommGroup W]
    (B : Coordinates p h a b H E U W)
    (L : Grid d H E U W)
    (u : Front p d h a) (v : Back p d h b)

abbrev Blank (p : ℕ) := Dig p 0

def first : Grid d H E U (Blank p) where
  F := L.leftU
  G := L.rightU
  D := L.targetU
  FW := 0
  GW := 0
  DW := 0
  a := L.a
  b := L.b
  T := B.slope u
  offset := B.offset u
  S := 0

def shifted : Grid d H E U W where
  F := L.leftU
  G := L.rightU
  D := L.targetU
  FW := L.leftW
  GW := L.rightW
  DW := L.targetW
  a := L.a
  b := L.b
  T := B.slope u
  offset := B.offset u
  S := B.shift v

theorem same_answer [Fintype E] (z : Position d H E) (y : Ax d H) :
    (B.shifted L u v).answer z y = L.answer z y := by
  unfold Table.answer
  apply sum_congr rfl
  intro j _
  have e : (B.shifted L u v).original z (z - (y,j)) (y,j) ↔
      L.original z (z - (y,j)) (y,j) := L.origin (sub_add_cancel _ _)
  rw [e]
  rfl

def frontRule : Rule (Fin (a+1)) U (Blank p) :=
  ⟨partialEq B.front,fun _ _ _ => True⟩

def tailRule : Rule (Fin (b+1)) U W :=
  ⟨fun _ => Eq,partialEq B.tail⟩

def frontGoal (z : Position d H E) (c : Ax d U) :=
  flatten B.front d (c - L.targetU z)

def sumGoal (x y : Position d H E) (c : Ax d U) :=
  flatten B.front d (c - (L.leftU x + L.rightU y))

def tailGoal (z x y : Position d H E) :=
  flatten B.tail d (L.targetW z - (L.leftW x + L.rightW y))

def projection (z : Position d H E) (i : Fin (d*a)) := evaluateAt (u i) (B.position d z)
def residual (z z' : Position d H E) (i : Fin (d*b)) :=
  evaluateAt (v i) (B.position d z') - evaluateAt (v i) (B.position d z)

theorem front_iff (r : ℕ) (z : Position d H E) (c : Ax d U) :
    (∀ i, B.frontRule.front (Choose.modes d a r i) (c i) ((B.first L u).targetU z i)) ↔
      agrees r (B.projection u z) (B.frontGoal L z c) := by
  rw [show B.frontRule.front = partialEq B.front from rfl,prefix_iff]
  have e : (B.first L u).targetU z = L.targetU z + (B.slope u z + B.offset u) :=
    add_assoc _ _ _
  rw [e,map_add,frontGoal,map_sub]
  apply forall_congr'
  intro i
  apply imp_congr_right
  intro _
  simp only [Pi.add_apply,Pi.sub_apply,B.front_at,projection]
  exact ⟨fun h => by rw [h]; abel,fun h => by rw [h]; abel⟩

theorem pair_iff (r : ℕ) (x y z : Position d H E) (add : x+y=z) (c : Ax d U) :
    (∀ i, B.frontRule.front (Choose.modes d a r i) (c i)
      ((B.first L u).leftU x i + (B.first L u).rightU y i)) ↔
      agrees r (B.projection u z) (B.sumGoal L x y c) := by
  have e : (B.first L u).leftU x + (B.first L u).rightU y =
      (L.leftU x + L.rightU y) + (B.slope u z + B.offset u) := by
    change L.leftU x + B.slope u x + (L.rightU y + B.slope u y + B.offset u) = _
    rw [← add,map_add]
    abel
  change (∀ i, partialEq B.front (Choose.modes d a r i) (c i)
      (((B.first L u).leftU x + (B.first L u).rightU y) i)) ↔ _
  rw [prefix_iff,e,map_add,sumGoal,map_sub]
  apply forall_congr'
  intro i
  apply imp_congr_right
  intro _
  simp only [Pi.add_apply,Pi.sub_apply,B.front_at,projection]
  exact ⟨fun h => by rw [h]; abel,fun h => by rw [h]; abel⟩

theorem tail_iff (r : ℕ) (z x y z' : Position d H E) (add : x+y=z') :
    (∀ i, B.tailRule.tail (Choose.modes d b r i) ((B.shifted L u v).targetW z i)
      ((B.shifted L u v).leftW x i + (B.shifted L u v).rightW y i)) ↔
      agrees r (B.residual v z z') (B.tailGoal L z x y) := by
  have e : (B.shifted L u v).leftW x + (B.shifted L u v).rightW y =
      (L.leftW x + L.rightW y) + B.shift v z' := by
    change L.leftW x + B.shift v x + (L.rightW y + B.shift v y) = _
    rw [← add,map_add]
    abel
  change (∀ i, partialEq B.tail (Choose.modes d b r i) ((L.targetW z + B.shift v z) i)
      (((B.shifted L u v).leftW x + (B.shifted L u v).rightW y) i)) ↔ _
  rw [prefix_iff,e,map_add,map_add (flatten B.tail d) (L.leftW x + L.rightW y),tailGoal,map_sub]
  apply forall_congr'
  intro i
  apply imp_congr_right
  intro _
  simp only [Pi.add_apply,Pi.sub_apply,B.tail_at,residual]
  constructor
  · intro h
    have q := eq_sub_iff_add_eq.mpr h.symm
    rw [q]
    abel
  · intro h
    rw [sub_eq_iff_eq_add.mp h]
    abel

end Coordinates
end Close.Choose
