import Submission.Close.Outer.Menu
import Submission.Close.Select.Dispatch

/-! A group is a target position and the high word of the second
source. Its low word is the only free summation variable. -/
noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 8192
set_option maxRecDepth 4096
set_option maxHeartbeats 1200000
open scoped Classical
namespace Close.Outer
open Word3 Word3.Ram BOne.Arrays Close.Choose
open Close.Color Word3.Rank Finset
namespace Tables

variable {p d n b c : ℕ} [Fact p.Prime] {H E : Type}
    [AddCommGroup H] [AddCommGroup E] [Fintype H] [Fintype E]

abbrev Loc (d : ℕ) (H E : Type) := Ax d (H × E)
abbrev GroupKey (H E : Type) := (H × E) × H
abbrev Query (d : ℕ) (H E : Type) := Ax d (GroupKey H E)
abbrev count (H E : Type) [Fintype H] [Fintype E] (d : ℕ) :=
  Fintype.card (GroupKey H E) ^ d

def key (i : Fin (count H E d)) : Query d H E :=
  (numbering (GroupKey H E) d).symm i

def dest (q : Query d H E) : Loc d H E := fun i => (q i).1
def snd (q : Query d H E) (k : Ax d E) : Loc d H E := fun i => ((q i).2,k i)
def fst (q : Query d H E) (k : Ax d E) : Loc d H E := dest q - snd q k

def group (x y : Loc d H E) : Query d H E := fun i => (x i + y i,(y i).1)
def low (y : Loc d H E) : Ax d E := fun i => (y i).2

def split (d : ℕ) (H E : Type) [AddCommGroup H] [AddCommGroup E] :
    (Loc d H E × Loc d H E) ≃ (Query d H E × Ax d E) where
  toFun z := (group z.1 z.2,low z.2)
  invFun z := (fst z.1 z.2,snd z.1 z.2)
  left_inv z := by
    change (z.1+z.2-z.2,z.2) = _
    rw [add_sub_cancel_right]
  right_inv z := by
    change ((fun i => ((dest z.1 - snd z.1 z.2) i + snd z.1 z.2 i,(z.1 i).2)),z.2) = _
    simp only [Pi.sub_apply,sub_add_cancel]
    rfl

structure Ink (p d n : ℕ) (H E : Type) where
  left : Loc d H E → Dig p n
  right : Loc d H E → Dig p n
  target : Loc d H E → Dig p n
  f : Loc d H E → ℤ
  g : Loc d H E → ℤ

namespace Ink
variable (u : Ink p d n H E)

def residual (q : Query d H E) (k : Ax d E) :=
  u.left (fst q k) + u.right (snd q k) - u.target (dest q)

def term (q : Query d H E) (k : Ax d E) :=
  if u.residual q k = 0 then u.f (fst q k) * u.g (snd q k) else 0

def query (q : Query d H E) := ∑ k : Ax d E, u.term q k
def output (i : Fin (count H E d)) := u.query (key i)

theorem restore (r : Loc d H E → ℤ) :
    ∑ i, r (dest (key i)) * u.output i =
      ∑ x, ∑ y, r (x+y) * (if u.left x + u.right y = u.target (x+y) then u.f x * u.g y else 0) := by
  let v := fun q => r (dest q) * u.query q
  rw [show (∑ i, r (dest (key i)) * u.output i) = ∑ q, v q from
    Equiv.sum_comp (numbering (GroupKey H E) d).symm v]
  unfold v query
  simp_rw [mul_sum]
  rw [← Fintype.sum_prod_type' (f := fun q k => r (dest q) * u.term q k),
    ← Equiv.sum_comp (split d H E),Fintype.sum_prod_type]
  apply sum_congr rfl
  intro x _
  apply sum_congr rfl
  intro y _
  change r (x+y) * (if u.left (x+y-y) + u.right y - u.target (x+y) = 0
    then u.f (x+y-y) * u.g y else 0) = _
  simp only [add_sub_cancel_right,sub_eq_zero]

end Ink
end Tables
end Close.Outer
