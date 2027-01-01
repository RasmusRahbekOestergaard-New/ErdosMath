import Submission.Close.Physical.Nine
import Mathlib.Data.Fin.VecNotation
import Mathlib.Algebra.Field.ZMod

/-! Twenty-three orientation representatives. We use just these
explicit linear maps and their translates. Exhaustion of all affine
maps is unnecessary. -/
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 2500000
namespace Close.Orbit
open Close.Physical Close.Physical.Nine Finset
open Shape

abbrev Kind := Fin 23
abbrev Pattern := Kind × Plane
abbrev Matrix2 := ZMod 3 × ZMod 3 × ZMod 3 × ZMod 3

def kind : Kind → Shape :=
  ![one,three,three,three,three,three,three,three,three,five,five,five,five,five,five,six,six,six,six,six,six,six,six]

def mat : Kind → Matrix2 :=
  ![(1,0,0,1),
    (1,0,0,1),
    (1,0,0,2),
    (1,0,1,2),
    (1,1,0,1),
    (1,1,0,2),
    (1,1,1,2),
    (1,2,0,1),
    (1,2,0,2),
    (1,0,0,1),
    (1,0,1,1),
    (1,0,2,1),
    (1,1,0,1),
    (1,1,0,2),
    (1,1,1,2),
    (1,0,0,1),
    (1,0,0,2),
    (1,0,1,2),
    (1,1,0,1),
    (1,1,0,2),
    (1,1,1,2),
    (1,2,0,1),
    (1,2,0,2)]

def back : Kind → Matrix2 :=
  ![(1,0,0,1),
    (1,0,0,1),
    (1,0,0,2),
    (1,0,1,2),
    (1,2,0,1),
    (1,1,0,2),
    (2,2,2,1),
    (1,1,0,1),
    (1,2,0,2),
    (1,0,0,1),
    (1,0,2,1),
    (1,0,1,1),
    (1,2,0,1),
    (1,1,0,2),
    (2,2,2,1),
    (1,0,0,1),
    (1,0,0,2),
    (1,0,1,2),
    (1,2,0,1),
    (1,1,0,2),
    (2,2,2,1),
    (1,1,0,1),
    (1,2,0,2)]

def act (m : Matrix2) (x : Plane) : Plane :=
  (m.1*x.1 + m.2.1*x.2,m.2.2.1*x.1 + m.2.2.2*x.2)

theorem left (i : Kind) (x : Plane) : act (back i) (act (mat i) x) = x := by
  revert i x
  decide +kernel

theorem right (i : Kind) (x : Plane) : act (mat i) (act (back i) x) = x := by
  revert i x
  decide +kernel

theorem add (m : Matrix2) (x y : Plane) : act m (x+y) = act m x + act m y := by
  apply Prod.ext <;> simp only [act,Prod.fst_add,Prod.snd_add,mul_add] <;> abel

def linear (i : Kind) : Equiv.Perm Plane := ⟨act (mat i),act (back i),left i,right i⟩

def affine (a : Pattern) : Nine.Affine where
  perm := (linear a.1).trans (Equiv.addLeft a.2)
  law x y := by
    change (a.2 + act (mat a.1) (x+y)) + (a.2 + act (mat a.1) 0) =
      (a.2 + act (mat a.1) x) + (a.2 + act (mat a.1) y)
    have z : act (mat a.1) 0 = 0 := by simp [act]
    rw [add,z]
    abel

def rep : Kind → Finset Plane :=
  ![{(0,0)},
    {(0,0),(1,0),(0,1)},
    {(0,0),(1,0),(0,2)},
    {(0,0),(1,1),(0,2)},
    {(0,0),(1,0),(1,1)},
    {(0,0),(1,0),(1,2)},
    {(0,0),(1,1),(1,2)},
    {(0,0),(1,0),(2,1)},
    {(0,0),(1,0),(2,2)},
    {(0,0),(1,0),(2,0),(0,1),(0,2)},
    {(0,0),(0,1),(1,1),(0,2),(2,2)},
    {(0,0),(0,1),(2,1),(0,2),(1,2)},
    {(0,0),(1,0),(2,0),(1,1),(2,2)},
    {(0,0),(1,0),(2,0),(2,1),(1,2)},
    {(0,0),(1,1),(2,1),(1,2),(2,2)},
    {(0,0),(1,0),(2,0),(0,1),(1,1),(0,2)},
    {(0,0),(1,0),(2,0),(0,1),(0,2),(1,2)},
    {(0,0),(1,0),(0,1),(1,1),(0,2),(2,2)},
    {(0,0),(1,0),(2,0),(1,1),(2,1),(2,2)},
    {(0,0),(1,0),(2,0),(2,1),(1,2),(2,2)},
    {(0,0),(2,0),(1,1),(2,1),(1,2),(2,2)},
    {(0,0),(1,0),(2,0),(0,1),(2,1),(1,2)},
    {(0,0),(1,0),(2,0),(1,1),(0,2),(2,2)}]

def shift (r : Plane) (s : Finset Plane) := s.image (fun i => r+i)

theorem rep_image (i : Kind) :
    (template (kind i)).image (fun j => act (mat i) (slot.symm j)) = rep i := by
  revert i
  decide +kernel

def site (a : Pattern) : Site := ⟨kind a.1,affine a⟩

theorem points (a : Pattern) : (site a).points = shift a.2 (rep a.1) := by
  rw [shift,← rep_image,image_image] <;> rfl

theorem rep_size (i : Kind) : (rep i).card ≤ 6 := by
  revert i
  decide +kernel

end Close.Orbit
