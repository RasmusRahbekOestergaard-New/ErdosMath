import Submission.Close.Screen.Exact

/-! The zero displacement exposes the full bit word. Every batch has
at least one missing string, including the empty string. These facts
remove the need for separate bounds on the tag and batch alphabets. -/
noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 8192
set_option maxRecDepth 4096
set_option maxHeartbeats 1200000
open scoped Classical
namespace Close.Screen
open Close.Physical Close.Join Close.Score Finset
open Close.Flags.Kind

variable {P A E U T I Q : Type}
    [AddCommGroup P] [AddCommGroup A] [AddCommGroup E] [AddCommGroup U]
    [Fintype I] [Fintype Q] (B : Board P A E U T I Q)
variable {G : Type} [AddCommGroup G] [AddCommGroup T] [AddCommGroup Q]
    (μ : Motion G T I Q)
variable [Fintype G] [Fintype T] [Fintype P] [Fintype A] [Fintype E] [Fintype U]

theorem zero_view (t : T) :
    Fintype.card (B.Eye μ (0,t)) = Fintype.card (Bits I Q) := by
  have no (i : I × Q) : ¬B.gap μ (0,t) i := by
    have e : μ.forward 0 i = i := by simp [Motion.forward]
    simp only [Board.gap,e,map_zero,add_zero]
    exact fun h => (by decide : true ≠ false) (h.1.symm.trans h.2)
  exact Fintype.card_congr (Equiv.arrowCongr (Equiv.subtypeUnivEquiv no) (Equiv.refl Bool))

theorem scan :
    Fintype.card (Word T I Q) ≤ ∑ b, Fintype.card (B.Eye μ b) := by
  unfold Word Board.Batch; rw [Fintype.card_prod,Fintype.sum_prod_type]
  have h := single_le_sum (f := fun g : G => ∑ t, Fintype.card (B.Eye μ (g,t)))
    (fun _ _ => Nat.zero_le _) (mem_univ (0 : G))
  simpa only [zero_view,sum_const,card_univ,smul_eq_mul] using h

theorem names :
    Fintype.card (B.Mode G) ≤ (∑ b, Fintype.card (B.Hole μ b)) + Fintype.card B.Exceptions := by
  simp only [Board.Mode,Fintype.card_sum]
  apply Nat.add_le_add _ le_rfl
  have h : ∑ _ : Board.Batch G T, 1 ≤ ∑ b, Fintype.card (B.Hole μ b) :=
    sum_le_sum fun _ _ => Fintype.card_pos
  simpa only [sum_const,card_univ,smul_eq_mul,mul_one] using h

end Close.Screen
