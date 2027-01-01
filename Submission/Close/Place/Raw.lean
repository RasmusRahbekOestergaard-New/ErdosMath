import Submission.Close.Place.Counts

/-! The unweighted costs depend only on the masks and the
displacement homomorphism. All decoder overhead is in card K. -/
noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 8192
set_option maxRecDepth 4096
set_option maxHeartbeats 100000
open scoped Classical Close.Space
namespace Close.Assign
open Finset Close.Physical Close.Physical.Nine Close.Histogram Close.Draw

open Close.Color
namespace Place

variable {G T I K P A E U : Type}
    [AddCommGroup T] [AddCommGroup K] [AddCommGroup G] [Fintype G] [Fintype T] [Fintype I] [Fintype K]
    [AddCommGroup P] [AddCommGroup A] [AddCommGroup E] [AddCommGroup U]
    (L : Plan T I) (μ : Motion G T I Plane) (q : Data T I P A E U)
    (d : K → Coordinate P A E U)
variable [Fintype P] [Fintype A] [Fintype E] [Fintype U]

def gap (g : G) (t : T) (i : I × Plane) :=
  source L t i = true ∧ source L (t+μ.tag g) (μ.forward g i) = false

def missing (g : G) (t : T) := (univ.filter (gap L μ g t)).card
def hidden (g : G) (t : T) := 2^missing L μ g t
def visible (g : G) (t : T) := 2^(Fintype.card (I × Plane) - missing L μ g t)
def holes := ∑ g, ∑ t, hidden L μ g t
def views := ∑ g, ∑ t, visible L μ g t

theorem gap_lift (g : G) (t : T × K) :
    (board L μ q d).gap (lift K μ) (g,t) = gap L μ g t.1 := rfl

theorem hole_lift (g : G) (t : T × K) :
    Fintype.card ((board L μ q d).Hole (lift K μ) (g,t)) = hidden L μ g t.1 := by
  unfold Board.Hole Cut.Missing; rw [Fintype.card_fun,Fintype.card_bool,Fintype.card_subtype] <;> rfl

theorem view_lift (g : G) (t : T × K) :
    Fintype.card ((board L μ q d).Eye (lift K μ) (g,t)) = visible L μ g t.1 := by
  unfold Board.Eye Cut.View; rw [Fintype.card_fun,Fintype.card_bool,Fintype.card_subtype]; change 2 ^ (univ.filter (fun i => ¬gap L μ g t.1 i)).card = _
  have a : (univ.filter (fun i => ¬gap L μ g t.1 i)) =
      (univ.filter (gap L μ g t.1))ᶜ := by
    ext i
    simp
  rw [a,card_compl] <;> rfl

theorem volume {g : G} {t : T} :
    hidden L μ g t * visible L μ g t = Fintype.card (Bits I Plane) := by
  have h : missing L μ g t ≤ Fintype.card (I × Plane) := card_le_univ _
  unfold Bits; rw [hidden,visible,← pow_add,Nat.add_sub_of_le h,Fintype.card_fun,Fintype.card_bool]

theorem hole_sum :
    ∑ b, Fintype.card ((board L μ q d).Hole (lift K μ) b) =
      Fintype.card K * holes L μ := by
  unfold Board.Batch; rw [Fintype.sum_prod_type]
  simp only [Fintype.sum_prod_type,hole_lift,sum_const,card_univ,smul_eq_mul,holes,mul_sum]

theorem view_sum :
    ∑ b, Fintype.card ((board L μ q d).Eye (lift K μ) b) =
      Fintype.card K * views L μ := by
  unfold Board.Batch; rw [Fintype.sum_prod_type]
  simp only [Fintype.sum_prod_type,view_lift,sum_const,card_univ,smul_eq_mul,views,mul_sum]

end Place
end Close.Assign
