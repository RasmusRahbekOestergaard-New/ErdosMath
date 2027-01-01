import Submission.Close.Screen.Collide

/-! Relate the raw costs used by the flag lemma to the physical
predicates, without assuming that every representation is accepted. -/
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
variable {V : Type} [AddCommGroup V] [Fintype V] [AddCommGroup T] [Fintype T] [AddCommGroup Q]
    {J : ℕ} (μ : Motion (BOne.Flag.Grid V J) T I Q)
variable [Fintype P] [Fintype A] [Fintype E] [Fintype U]

abbrev Batch (V T : Type) (J : ℕ) := Board.Batch (BOne.Flag.Grid V J) T

theorem one_view (b : Batch V T J) :
    Flags.raw B μ qualified (.inl b) = kept B μ b := by
  change (∑ v : B.Eye μ b, Close.Score.flag (decide (B.screen μ b v) = true)) = _
  simp only [kept,decide_eq_true_eq]

theorem all_view (b : Batch V T J) :
    Flags.raw B μ joint (.inl b) = Fintype.card (B.Hole μ b) * kept B μ b := by
  let f := B.real μ (fun _ => ⊥) J
  change (∑ a : B.Hole μ b, ∑ v : B.Eye μ b,
    Close.Score.flag (Count.localTest f false b a v)) = _
  simp only [Count.localTest,f,Board.real,Bool.false_eq_true,false_implies,and_true,
    decide_eq_true_eq,sum_const,card_univ,smul_eq_mul,kept]

theorem one_row (b : Batch V T J) :
    Flags.raw B μ coincident (.inl b) ≤ kept B μ b + incidental B μ b := by
  let f := B.real μ (fun _ => ⊥) J
  change (∑ a : B.Hole μ b, ∑ v : B.Eye μ b,
    Close.Score.flag (Count.localTest f true b a v)) ≤ _
  apply le_trans _ (rows B μ b)
  refine le_of_eq (sum_congr rfl fun a _ => sum_congr rfl fun v _ => flag_congr ?_)
  have src : f.src ⟨b,a,v⟩ = B.index (B.whole μ b a v) :=
    B.real_source μ _ _ _
  have dst : f.dst ⟨b,a,v⟩ = B.index (μ.turn b.1 (B.whole μ b a v)) :=
    B.real_target μ _ _ _
  rw [Count.localTest,src,dst]
  change (decide (B.screen μ b v) = true ∧ (true = true → _)) ↔ _
  simp only [decide_eq_true_eq,true_implies,Board.index,onRow]

theorem test_total :
    Flags.sum B μ qualified = (∑ b, kept B μ b) + Fintype.card B.Exceptions := by
  rw [Flags.plus]
  simp_rw [one_view]

theorem across :
    Flags.sum B μ joint =
      (∑ b, Fintype.card (B.Hole μ b)*kept B μ b) + Fintype.card B.Exceptions := by
  rw [Flags.plus]
  simp_rw [all_view]

theorem collision :
    Flags.sum B μ coincident ≤ Flags.sum B μ qualified + count B μ := by
  rw [Flags.plus,test_total,← total,add_right_comm (∑ b, kept B μ b)]
  apply Nat.add_le_add _ le_rfl
  rw [← sum_add_distrib]
  exact sum_le_sum fun b _ => one_row B μ b

theorem visits {m : ℕ} (h : Sieve B m) :
    (∑ b, kept B μ b) * m ≤ ∑ b, Fintype.card (B.Eye μ b) := by
  rw [sum_mul]
  exact sum_le_sum (fun b _ => portion B μ h b)

theorem full {m : ℕ} (h : Sieve B m) :
    (∑ b, Fintype.card (B.Hole μ b)*kept B μ b) * m ≤
      Fintype.card (BOne.Flag.Grid V J) * Fintype.card (Word T I Q) := by
  rw [sum_mul]
  apply (sum_le_sum (fun b _ => through B μ h b)).trans_eq
  simp only [sum_const,card_univ,smul_eq_mul,Board.Batch,Word,Fintype.card_prod,
    mul_assoc]

end Close.Screen
