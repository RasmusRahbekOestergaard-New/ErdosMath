import Submission.Close.Select.Coordinates

/-! Every candidate is an actual polynomial-menu row. Its affine part
is evaluated at the homogenized position. Removing its constant term
produces the additive map for the left input and for the tail. -/
noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 8192
set_option maxRecDepth 4096
set_option maxHeartbeats 1200000
open scoped Classical
namespace Close.Choose
open Close.Color Close.Join Close.Join.Sheet Close.Score Word3 Word3.Rank Finset

abbrev Candidate (p n : ℕ) := Index p (n+1) 2
abbrev Plan (p n r : ℕ) := Fin r → Candidate p n

section Fields
variable {p n r : ℕ} [Fact p.Prime]

def evaluateAt (m : Candidate p n) (z : Dig p n) :=
  menu p (n+1) 2 m (BOne.Menu.homogenize z)

theorem uniform (p n : ℕ) [Fact p.Prime] :
    BOne.Menu.Uniform (evaluateAt (p := p) (n := n)) :=
  BOne.Menu.affine (Function.Embedding.refl _) (menu_balanced p (n+1) 2) le_rfl

theorem affine (m : Candidate p n) (x y : Dig p n) :
    evaluateAt m (x+y) + evaluateAt m 0 = evaluateAt m x + evaluateAt m y := by
  have e : BOne.Menu.homogenize (x+y) + BOne.Menu.homogenize 0 =
      BOne.Menu.homogenize x + BOne.Menu.homogenize y := by
    funext i
    cases i using Fin.cases with
    | zero => rfl
    | succ j => simp [BOne.Menu.homogenize]
  unfold evaluateAt
  rw [← map_add,← map_add,e]

def linear (t : Plan p n r) : Dig p n →+ Dig p r where
  toFun z i := evaluateAt (t i) z - evaluateAt (t i) 0
  map_zero' := funext fun _ => sub_self _
  map_add' x y := by
    funext i
    change evaluateAt (t i) (x+y) - evaluateAt (t i) 0 =
      (evaluateAt (t i) x - evaluateAt (t i) 0) + (evaluateAt (t i) y - evaluateAt (t i) 0)
    have g := affine (t i) x y
    rw [eq_sub_iff_add_eq.mpr g]
    abel

theorem difference {x y : Dig p n} (h : x ≠ y) (c : ZMod p)
    (s : Finset (Candidate p n)) (v : ∀ m ∈ s, evaluateAt m y - evaluateAt m x = c) :
    s.card * p ≤ 2 * Fintype.card (Candidate p n) := by
  let z := BOne.Menu.homogenize y - BOne.Menu.homogenize x
  have nz : z ≠ 0 := by
    intro e
    have q := sub_eq_zero.mp e
    exact h (funext fun j => by simpa [BOne.Menu.homogenize] using congrFun q.symm j.succ)
  apply BOne.Menu.single (menu_balanced p (n+1) 2) (by decide) nz c
  intro m hm
  unfold z
  rw [map_sub]
  exact v m hm

end Fields

namespace Coordinates
variable {p d h a b : ℕ} [Fact p.Prime] {H E U W : Type}
    [AddCommGroup H] [AddCommGroup E] [AddCommGroup U] [AddCommGroup W]
    (B : Coordinates p h a b H E U W)

abbrev Front (p d h a : ℕ) := Plan p (d*h) (d*a)
abbrev Back (p d h b : ℕ) := Plan p (d*h) (d*b)

def slope (u : Front p d h a) : Position d H E →+ Ax d U :=
  (flatten B.front d).symm.toAddMonoidHom.comp ((linear u).comp (B.position d).toAddMonoidHom)

def offset (u : Front p d h a) :=
  (flatten B.front d).symm (fun i => evaluateAt (u i) 0)

def shift (v : Back p d h b) : Position d H E →+ Ax d W :=
  (flatten B.tail d).symm.toAddMonoidHom.comp ((linear v).comp (B.position d).toAddMonoidHom)

theorem front_at (u : Front p d h a) (z : Position d H E) (i : Fin (d*a)) :
    flatten B.front d (B.slope u z + B.offset u) i = evaluateAt (u i) (B.position d z) := by
  rw [map_add]
  simp [slope,offset,linear]

theorem tail_at (v : Back p d h b) (z : Position d H E) (i : Fin (d*b)) :
    flatten B.tail d (B.shift v z) i =
      evaluateAt (v i) (B.position d z) - evaluateAt (v i) 0 := by
  simp [shift,linear]

end Coordinates
end Close.Choose
