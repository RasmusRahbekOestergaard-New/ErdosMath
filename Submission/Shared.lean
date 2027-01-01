import Submission.Scores
import Submission.Trial.Bridge

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 16384
set_option maxRecDepth 8192
set_option maxHeartbeats 800000
open scoped Classical
namespace Close.Shape.Shared
open Word3.Format
variable (I F J O K : Type) [Fintype I] [Fintype F] [Fintype J] [Fintype O] [Fintype K]
abbrev size : Size := ⟨Fintype.card I,Fintype.card F,1,Fintype.card J,Fintype.card O,Fintype.card K⟩
abbrev Alphabet := (F × I × J) ⊕ (I × O) ⊕ (F × K)
variable {I F J O K}
abbrev enc {A : Type} [Fintype A] := Fintype.equivFin A
variable {P V : Type} [Add V] [Fintype V]
    (M : Close.Tensor.Block P I O J K V) (u : Close.Tensor.Transform V F)

def four : Four ℚ (Alphabet I F J O K) (size I F J O K) where
  left x i f j := match x with
    | .inl a => if enc a.2.1 = i ∧ enc a.1 = f ∧ enc a.2.2 = j then 1 else 0
    | _ => 0
  out x i _ o := match x with
    | .inr (.inl c) => if enc c.1 = i ∧ enc c.2 = o then 1 else 0
    | _ => 0
  right x f _ k := match x with
    | .inr (.inr b) => if enc b.1 = f ∧ enc b.2 = k then 1 else 0
    | _ => 0
  coeff t := M.D u (enc.symm (AC t)) (enc.symm (CC t)) (enc.symm (AA t))
    (enc.symm (BB t)) (enc.symm (AB t))

def realizes : BOne.Cap.Realizes (M.shared u) (four M u).value where
  x := Sum.inl
  y c := .inr (.inl c)
  z b := .inr (.inr b)
  eq a c b := by
    let t : Index (size I F J O K) := (((((enc c.1,enc a.1),0),enc a.2.2),enc c.2),enc b.2)
    unfold Four.value
    rw [Finset.sum_eq_single t]
    · simp [four,t,AC,AB,CB,AA,CC,BB,Close.Tensor.Block.shared,ite_mul,mul_ite]; split_ifs <;> rfl
    · rintro ⟨⟨⟨⟨⟨i,f⟩,v⟩,j⟩,o⟩,k⟩ _ ne
      have hv : v = (0:Fin 1) := Subsingleton.elim _ _
      simp [four,AC,AB,CB,AA,CC,BB]
      intro _ hk hi ho _ hf hj
      exact (ne (by simp [t,← hi,← hf,hv,← hj,← ho,← hk])).elim
    · simp
end Close.Shape.Shared
