import Submission.Close.Flags.Fees

/-! Unweighted charges separate the exceptional cases exactly. The
raw view sum bounds the orbit numerator. The exceptional count is
also bounded by the charge for missing coordinates. -/
noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 8192
set_option maxRecDepth 4096
set_option maxHeartbeats 1200000
open scoped Classical
namespace Close.Flags
open Close.Output BOne.Flag Finset
open Close.Physical Kind
variable {P A E U T I Q : Type}
    [AddCommGroup P] [AddCommGroup A] [AddCommGroup E] [AddCommGroup U]
    [Fintype I] [Fintype Q] (B : Board P A E U T I Q)
variable {V : Type} [AddCommGroup V] [Fintype V] [AddCommGroup T] [Fintype T] [AddCommGroup Q]
    {J : ℕ} (μ : Motion (Grid V J) T I Q)
variable [Fintype P] [Fintype A] [Fintype E] [Fintype U]

theorem plus (i : Kind) :
    Flags.sum B μ i =
      (∑ b : Board.Batch (Grid V J) T, raw B μ i (.inl b)) + Fintype.card B.Exceptions := by
  unfold Flags.sum
  rw [Fintype.sum_sum_type]
  have e (x : B.Exceptions) : raw B μ i (.inr x) = 1 := by
    cases i with
    | holes => exact Fintype.card_unit
    | views => exact Fintype.card_unit
    | qualified =>
      change (∑ _v : Unit, Score.flag (true = true)) = 1
      simp [Score.flag]
    | coincident =>
      change (∑ _a : Unit, ∑ _v : Unit, Score.flag (true = true ∧
        (true = true → x.val.1.1 = (0 + x.val.1).1))) = 1
      simp [Score.flag]
    | joint =>
      change (∑ _a : Unit, ∑ _v : Unit, Score.flag (true = true ∧
        (false = true → x.val.1.1 = (0 + x.val.1).1))) = 1
      simp [Score.flag]
  simp [e]

theorem raw_views :
    Flags.sum B μ views = (∑ b, Fintype.card (B.Eye μ b)) + Fintype.card B.Exceptions := by
  rw [plus] <;> rfl

theorem raw_holes :
    Flags.sum B μ holes = (∑ b, Fintype.card (B.Hole μ b)) + Fintype.card B.Exceptions := by
  rw [plus] <;> rfl

theorem orbit_cost {q r s : ℕ}
    (hq : q ≤ Fintype.card V ^ J) (hv : Flags.sum B μ views ≤ r*q)
    (hh : Flags.sum B μ holes ≤ s) : Output.count B μ ≤ r+s := by
  rw [raw_views] at hv
  rw [raw_holes] at hh
  unfold Output.count
  apply Nat.add_le_add _ ((Nat.le_add_left ..).trans hh)
  have h : Fintype.card (Grid V J) = Fintype.card V^J := by
    simp only [Grid,Fintype.card_fun,Fintype.card_fin]
  refine Nat.le_of_mul_le_mul_right ?_ (Fintype.card_pos (α := Grid V J))
  apply le_trans (Nat.div_mul_le_self _ _)
  rw [h]
  exact ((Nat.le_add_right ..).trans hv).trans (Nat.mul_le_mul_left _ hq)

end Close.Flags
