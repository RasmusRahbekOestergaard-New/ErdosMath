import Submission.Close.Physical.Motion

/-! Split a binary vector on any subset of sites. The two extensions
have disjoint support, so applying any additive digit table to their
union splits into two independent evaluations. -/
noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 8192
set_option maxRecDepth 4096
set_option maxHeartbeats 1200000
open scoped Classical
namespace Close.Physical
open Close.Color Close.Join Close.Join.Sheet Face.Rows.Table Finset
namespace Cut

variable {C : Type} (p : C → Prop)
abbrev Missing (p : C → Prop) := {i : C // p i} → Bool
abbrev View (p : C → Prop) := {i : C // ¬p i} → Bool

def hidden (x : C → Bool) : Missing p := fun i => x i.val
def visible (x : C → Bool) : View p := fun i => x i.val

def full (a : Missing p) (v : View p) (i : C) :=
  if h : p i then a ⟨i,h⟩ else v ⟨i,h⟩

def left (a : Missing p) := full p a (fun _ => false)
def right (v : View p) := full p (fun _ => false) v

@[simp] theorem restore (x : C → Bool) : full p (hidden p x) (visible p x) = x := by
  funext i
  by_cases h : p i <;> simp [full,h,hidden,visible]

@[simp] theorem restore_left (a : Missing p) (v : View p) : hidden p (full p a v) = a := by
  funext i
  simp [full,hidden,i.property]

@[simp] theorem restore_right (a : Missing p) (v : View p) : visible p (full p a v) = v := by
  funext i
  simp [full,visible,i.property]

def equiv : Missing p × View p ≃ (C → Bool) where
  toFun x := full p x.1 x.2
  invFun x := (hidden p x,visible p x)
  left_inv x := by simp
  right_inv _ := restore _ _

theorem on_view (a : Missing p) (v : View p) (i : C) (h : ¬p i) :
    full p a v i = right p v i := by simp [full,right,h]

theorem split {A : Type} [AddZeroClass A] (a : Missing p) (v : View p)
    (i : C) (x : A) :
    (if full p a v i then x else 0) =
      (if left p a i then x else 0) + (if right p v i then x else 0) := by
  by_cases h : p i <;> simp [left,right,full,h]

variable [Fintype C]

theorem size : Fintype.card (Missing p) * Fintype.card (View p) = 2 ^ Fintype.card C := by
  rw [← Fintype.card_prod,Fintype.card_congr (equiv p),Fintype.card_fun,Fintype.card_bool]

theorem hidden_size : Fintype.card (Missing p) = 2^((univ : Finset C).filter p).card := by
  rw [Fintype.card_fun,Fintype.card_bool,Fintype.card_subtype]

theorem visible_size : Fintype.card (View p) = 2^((univ : Finset C).filter (fun i => ¬p i)).card := by
  rw [Fintype.card_fun,Fintype.card_bool,Fintype.card_subtype]

end Cut
end Close.Physical
