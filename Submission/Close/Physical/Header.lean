import Submission.Close.Physical.Program

/-! A common per-site weight supplies a linear function of the two
vectors of population counts. The common tag offset cancels, while
the two independent spare offsets are constant on a tag orbit. -/
noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 8192
set_option maxRecDepth 4096
set_option maxHeartbeats 1200000
open scoped Classical
namespace Close.Physical
open Close.Color Close.Join Close.Join.Sheet Face.Rows.Table Finset

structure Tiles (P A E U T I Q : Type) where
  mask : T → I × Q → Bool
  weight : I → P
  offset : T → P
  spare : Finset T → P × P
  bias : T → (A × E) × U
  digit : T → I × Q → (A × E) × U
  rest : T → Bits I Q → A
  rowOK : T → Bits I Q → Bool
  supply : T → Bits I Q → Bool

namespace Tiles

variable {P A E U T I Q G : Type}
    [AddCommGroup P] [AddCommGroup A] [AddCommGroup E] [AddCommGroup U]
    [AddCommGroup Q] [AddCommGroup T] [AddCommGroup G]
    [Fintype I] [Fintype Q] [Fintype G] [Fintype T]
    (D : Tiles P A E U T I Q) (μ : Motion G T I Q)

def tags (t : T) := univ.image (fun g => t + μ.tag g)

theorem tags_eq (t : T) (g : G) : tags μ (t + μ.tag g) = tags μ t := by
  ext y
  constructor
  · intro h
    obtain ⟨k,_,rfl⟩ := mem_image.mp h
    exact mem_image.mpr ⟨g+k,mem_univ _,by rw [map_add,add_assoc]⟩
  · intro h
    obtain ⟨k,_,rfl⟩ := mem_image.mp h
    exact mem_image.mpr ⟨k-g,mem_univ _,by rw [map_sub]; abel⟩

def value (x : Bits I Q) := ∑ i, if x i then D.weight i.1 else 0

def insert (h : P) (r : (A × E) × U) : R P A E U := (((h,r.1.1),r.1.2),r.2)

def board : Board P A E U T I Q where
  mask := D.mask
  bias t := insert (D.offset t + (D.spare (tags μ t)).1) (D.bias t)
  coeff t i := insert (D.weight i.1) (D.digit t i)
  decode t x := (-D.value x + D.offset t + (D.spare (tags μ t)).2,D.rest t x)
  rowOK := D.rowOK
  supply := D.supply

def first : R P A E U →+ P where
  toFun x := x.1.1.1
  map_zero' := rfl
  map_add' _ _ := rfl

theorem row_value (x : Word T I Q) :
    ((D.board μ).linear x).1.1.1 = D.value ((D.board μ).rowBits x) := by
  change first ((D.board μ).linear x) = _
  rw [Board.linear,map_sum]
  refine sum_congr rfl fun i _ => ?_
  by_cases h : (D.board μ).rowBits x i = true
  · rw [if_pos h,if_pos h]
    rfl
  · rw [if_neg h,if_neg h,map_zero]

theorem total_value (x : Word T I Q) :
    D.value ((D.board μ).rowBits x) + D.value ((D.board μ).colBits x) = D.value x.2 := by
  unfold value
  rw [← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  cases h : (D.board μ).mask x.1 i <;> simp [Board.rowBits,Board.colBits,h]

theorem head_value (x : Word T I Q) :
    head ((D.board μ).index x) =
      D.value x.2 + (D.spare (tags μ x.1)).1 - (D.spare (tags μ x.1)).2 := by
  change ((D.board μ).linear x).1.1.1 + (D.offset x.1 + (D.spare (tags μ x.1)).1) -
      (-D.value ((D.board μ).colBits x) + D.offset x.1 + (D.spare (tags μ x.1)).2) = _
  rw [D.row_value,← D.total_value μ x]
  abel

theorem value_turn (g : G) (x : Word T I Q) :
    D.value (μ.turn g x).2 = D.value x.2 := by
  unfold value
  refine Fintype.sum_equiv (μ.forward g).symm _ _ ?_
  intro i
  rfl

theorem header (g : G) (x : Word T I Q) :
    head ((D.board μ).index (μ.turn g x)) = head ((D.board μ).index x) := by
  rw [D.head_value,D.head_value,D.value_turn]
  change D.value x.2 + (D.spare (tags μ (x.1 + μ.tag g))).1 -
    (D.spare (tags μ (x.1 + μ.tag g))).2 = _
  rw [tags_eq]

theorem orbit_header (x y : Atom P A E U)
    (h : (D.board μ).name μ x = (D.board μ).name μ y) : head x = head y := by
  let B := D.board μ
  have idx {z : Atom P A E U} (hz : B.covered z) : B.index (B.chosen z) = z := by
    have mem : B.chosen z ∈ B.fibre z := by
      rw [Board.chosen,dif_pos hz]
      exact pick_mem _ _
    exact (Finset.mem_filter.mp mem).2.2
  rcases B.name_cases μ h with ⟨a,b,e⟩ | ⟨_,rfl⟩
  · have eq := D.header μ (μ.label (B.chosen y) - μ.label (B.chosen x)) (B.chosen x)
    rw [μ.difference e,idx a,idx b] at eq
    exact eq.symm
  · rfl

end Tiles
end Close.Physical
