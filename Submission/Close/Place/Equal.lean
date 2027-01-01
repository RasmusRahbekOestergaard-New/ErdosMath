import Submission.Close.Place.Decode

/-! Translations do not affect coincidences within a displacement.
The number of copies, not its square, multiplies the count. -/
noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 8192
set_option maxRecDepth 4096
set_option maxHeartbeats 1200000
open scoped Classical
namespace Close.Assign
open Finset Close.Physical Close.Physical.Nine Close.Histogram Close.Draw

open Close.Color
namespace Place

variable {G T I K P A E U : Type}
    [AddCommGroup T] [AddCommGroup K] [AddCommGroup G] [Fintype G] [Fintype T] [Fintype I] [Fintype K]
    [AddCommGroup P] [AddCommGroup A] [AddCommGroup E] [AddCommGroup U]
    (L : Plan T I) (μ : Motion G T I Plane) (q : Data T I P A E U)
    (d : K → Coordinate P A E U)

def position : Suffix A E U →+ A × E := AddMonoidHom.fst _ _

theorem onto : Function.Surjective (position (A := A) (E := E) (U := U)) :=
  fun z => ⟨(z,0),rfl⟩

def append (k : K) (x : Word T I Plane) : Word (T × K) I Plane := ((x.1,k),x.2)

theorem motion (k : K) (g : G) (x : Word T I Plane) :
    (lift K μ).turn g (append k x) = append k (μ.turn g x) := by
  change (((x.1 + μ.tag g,k+0)),x.2 ∘ (μ.forward g).symm) = _
  rw [add_zero] <;> rfl

theorem signature (k : K) (x : Word T I Plane) :
    Screen.signature (board L μ q d) (append k x) = append k (tagRow L x) := by
  rw [Screen.signature,append,rowBits] <;> rfl

theorem residual (k : K) (x : Word T I Plane) :
    Screen.residual (board L μ q d) (append k x) =
      label position q (tagRow L x) + (d k).1.2.1 := by
  rw [Screen.residual,append,first,rowBits] <;> rfl

theorem separate {k : K} {x y : Word T I Plane} :
    append k x = append k y ↔ x = y := by
  constructor
  · intro h
    exact congrArg (fun z : Word (T × K) I Plane => (z.1.1,z.2)) h
  · exact congrArg (append k)

theorem preserved (k : K) (x y : Word T I Plane) :
    Screen.conflict (board L μ q d) (append k x) (append k y) ↔
      conflict L position q x y := by
  simp only [Screen.conflict,signature,residual,ne_eq,separate,add_left_inj,conflict]

def shuffle (T I K : Type) :
    Word (T × K) I Plane ≃ K × Word T I Plane where
  toFun x := (x.1.2,x.1.1,x.2)
  invFun z := append z.1 z.2
  left_inv _ := rfl
  right_inv _ := rfl

theorem collision :
    Screen.count (board L μ q d) (lift K μ) =
      Fintype.card K * incidents L μ position q := by
  unfold Screen.count incidents
  rw [mul_sum]
  refine sum_congr rfl fun g _ => ?_
  let F := fun (x : Word T I Plane) => Score.flag (conflict L position q x (μ.turn g x))
  have a : Fintype.card K * ∑ x, F x = ∑ z : K × Word T I Plane, F z.2 := by
    conv_rhs => rw [Fintype.sum_prod_type]; simp only [sum_const,card_univ,smul_eq_mul]
  refine Eq.trans ?_ a.symm
  refine Finset.sum_equiv (shuffle T I K) (fun x => by simp) ?_
  intro x _
  obtain ⟨⟨t,k⟩,w⟩ := x
  change Score.flag (Screen.conflict (board L μ q d) (append k (t,w))
    ((lift K μ).turn g (append k (t,w)))) = F (t,w)
  rw [motion,propext (preserved L μ q d k (t,w) (μ.turn g (t,w)))]
end Place
end Close.Assign
