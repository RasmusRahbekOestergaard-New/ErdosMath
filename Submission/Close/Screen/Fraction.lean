import Submission.Close.Flags.Totals

/-! If the supply filter accepts at most a given fraction of full
words of every tag, it accepts at most the same fraction of views.
The missing string and the entire visible string are counted with
their true multiplicities. -/
noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 8192
set_option maxRecDepth 4096
set_option maxHeartbeats 1200000
open scoped Classical
namespace Close.Screen
open Close.Physical Close.Join Close.Score Finset

variable {P A E U T I Q : Type}
    [AddCommGroup P] [AddCommGroup A] [AddCommGroup E] [AddCommGroup U]
    [Fintype I] [Fintype Q] (B : Board P A E U T I Q)
variable {G : Type} [AddCommGroup G] [AddCommGroup T] [AddCommGroup Q]
    (μ : Motion G T I Q)
variable [Fintype G] [Fintype T] [Fintype P] [Fintype A] [Fintype E] [Fintype U]

def density (t : T) := ∑ x : Bits I Q, Close.Score.flag (B.newOK (t,x) = true)

def Sieve (m : ℕ) :=
  ∀ t, density B t * m ≤ Fintype.card (Bits I Q)

def rotate (b : Board.Batch G T) : B.Hole μ b × B.Eye μ b ≃ Bits I Q :=
  (Cut.equiv (B.gap μ b)).trans
    (Equiv.arrowCongr (μ.forward b.1) (Equiv.refl Bool))

theorem rectangular (b : Board.Batch G T) :
    Fintype.card (B.Hole μ b) * Fintype.card (B.Eye μ b) = Fintype.card (Bits I Q) := by
  rw [← Fintype.card_prod]
  exact Fintype.card_congr (rotate B μ b)

def passing (b : Board.Batch G T) :=
  ∑ v : B.Eye μ b, Close.Score.flag (B.newOK (μ.turn b.1 (B.view μ b v)) = true)

def kept (b : Board.Batch G T) :=
  ∑ v : B.Eye μ b, Close.Score.flag (B.screen μ b v)

theorem kept_le (b : Board.Batch G T) : kept B μ b ≤ passing B μ b := by
  apply sum_le_sum
  intro v _
  by_cases h : B.screen μ b v
  · simp [Close.Score.flag,h,h.2]
  · simp [Close.Score.flag,h]

theorem numerator (b : Board.Batch G T) :
    density B (b.2 + μ.tag b.1) = Fintype.card (B.Hole μ b) * passing B μ b := by
  let f := fun x : Bits I Q => Close.Score.flag (B.newOK (b.2 + μ.tag b.1,x) = true)
  have e := (rotate B μ b).sum_comp f
  rw [Fintype.sum_prod_type] at e
  have point (a : B.Hole μ b) (v : B.Eye μ b) :
      f (rotate B μ b (a,v)) = Close.Score.flag (B.newOK (μ.turn b.1 (B.view μ b v)) = true) := by
    change Close.Score.flag (B.newOK (μ.turn b.1 (B.whole μ b a v)) = true) = _
    rw [B.histogram]
  simp_rw [point] at e
  rw [sum_const,card_univ,smul_eq_mul] at e
  exact e.symm

variable {m : ℕ}

theorem portion (h : Sieve B m) (b : Board.Batch G T) :
    kept B μ b * m ≤ Fintype.card (B.Eye μ b) := by
  have e := h (b.2 + μ.tag b.1)
  rw [numerator B μ b,← rectangular B μ b,mul_assoc] at e
  exact (Nat.mul_le_mul_right _ (kept_le B μ b)).trans
    (Nat.le_of_mul_le_mul_left e Fintype.card_pos)

theorem through (h : Sieve B m) (b : Board.Batch G T) :
    Fintype.card (B.Hole μ b) * kept B μ b * m ≤ Fintype.card (Bits I Q) := by
  rw [mul_assoc,← rectangular B μ b]
  exact Nat.mul_le_mul_left _ (portion B μ h b)

end Close.Screen
