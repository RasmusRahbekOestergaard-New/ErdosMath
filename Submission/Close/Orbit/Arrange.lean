import Submission.Close.Orbit.Choice
import Submission.Close.Place.Result

/-! Realize the histogram draw by an actual permutation of the
prescribed site type. Coordinates within each fiber may be numbered
in any order. -/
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

variable {T I X : Type} [Fintype I] {k c : ℕ}

def color (x : Layout I k) (i : I) := kind (x.val i).1

attribute [-instance] Close.Space.planeEq
theorem color_count (x : Layout I k) (s : Shape) :
    hist (color x) s = sites s * (216*k) := by
  rw [hist,Fintype.card_subtype,card_filter]
  change (∑ i, if kind (x.val i).1 = s then 1 else 0) = _
  rw [hist_weight x.val (fun b => if kind b.1 = s then 1 else 0)]; erw [x.property]
  simp only [mul_ite,mul_one,mul_zero,← sum_filter,weighted]

theorem boxes_count (c : ℕ) (s : Shape) :
    hist (fun x : Boxes c => x.1) s = sites s*c := by
  let B : Order Unit c := ⟨fun _ => Equiv.refl _,fun _ _ => Affine.translate 0⟩
  rw [hist,Fintype.card_subtype]
  exact B.number () s

def part (hc : c = 216*k) (x : Layout (Boxes c) k) (s : Shape) :
    {i // color x i = s} ≃ {i : Boxes c // i.1 = s} :=
  Fintype.equivOfCardEq ((color_count x s).trans
    ((congrArg (sites s * ·) hc.symm).trans (boxes_count c s).symm))

def arrange (hc : c = 216*k) (x : Layout (Boxes c) k) : Equiv.Perm (Boxes c) :=
  Equiv.ofFiberEquiv (g := fun i : Boxes c => i.1) (part hc x)

theorem arrange_kind (hc : c = 216*k) (x : Layout (Boxes c) k) (i : Boxes c) :
    (arrange hc x i).1 = kind (x.val i).1 :=
  Equiv.ofFiberEquiv_map (f := color x) (g := fun i : Boxes c => i.1) (part hc x) i

def order (hc : c = 216*k) (D : Seeds (Boxes c) X T k) : Order T c where
  arrange t := arrange hc (D.2 t)
  affine t i := affine ((D.2 t).val i)

def plan (D : Seeds I X T k) : Plan T I := fun t i => site ((D.2 t).val i)

theorem plan_order (hc : c = 216*k) (D : Seeds (Boxes c) X T k) :
    (order hc D).plan = plan D := by
  funext t i
  change Site.mk (arrange hc (D.2 t) i).1 _ = _
  rw [arrange_kind] <;> rfl

end Close.Orbit
