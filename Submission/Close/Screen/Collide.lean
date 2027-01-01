import Submission.Close.Screen.Fraction

/-! Split the same-position charge before choosing the row decoder.
If the physical keys coincide, a kept view has at most one missing
word. Otherwise charge only equality of the residual coordinates of
the positions. All row and supply filters may be dropped there. -/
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

def signature (x : Word T I Q) := (x.1,B.rowBits x)
def residual (x : Word T I Q) := ((B.row x).1.1.2,(B.row x).1.2)

def conflict (x y : Word T I Q) :=
  signature B x ≠ signature B y ∧ residual B x = residual B y

def clash (z : B.Record μ) := conflict B (B.raw μ z) (B.moved μ z)

def count :=
  ∑ g, ∑ x, Close.Score.flag (conflict B x (μ.turn g x))

def incidental (b : Board.Batch G T) :=
  ∑ a : B.Hole μ b, ∑ v : B.Eye μ b, Close.Score.flag (clash B μ ⟨b,a,v⟩)

theorem total : (∑ b, incidental B μ b) = count B μ := by
  have e := (B.records μ).sum_comp
    (fun z => Close.Score.flag (conflict B z.2 (μ.turn z.1 z.2)))
  rw [Fintype.sum_sigma,Fintype.sum_prod_type] at e
  unfold incidental count
  simpa only [Fintype.sum_prod_type] using! e

def aligned (b : Board.Batch G T) (a : B.Hole μ b) (v : B.Eye μ b) :=
  B.screen μ b v ∧ signature B (B.whole μ b a v) =
    signature B (μ.turn b.1 (B.whole μ b a v))

theorem unique (b : Board.Batch G T) (v : B.Eye μ b) (a c : B.Hole μ b)
    (h : aligned B μ b a v) (k : aligned B μ b c v) : a = c := by
  have f (u : B.Hole μ b) (e : aligned B μ b u v) :
      B.restoreView μ ⟨b,v⟩ = B.whole μ b u v :=
    B.restore_record μ ⟨b,u,v⟩ (congrArg Prod.snd e.2)
  have same : Cut.full (B.gap μ b) a v = Cut.full (B.gap μ b) c v :=
    congrArg Prod.snd ((f a h).symm.trans (f c k))
  simpa only [Cut.restore_left] using congrArg (Cut.hidden (B.gap μ b)) same

theorem few (b : Board.Batch G T) (v : B.Eye μ b) :
    (∑ a, Close.Score.flag (aligned B μ b a v)) ≤ Close.Score.flag (B.screen μ b v) := by
  by_cases h : ∃ a, aligned B μ b a v
  · obtain ⟨a,ha⟩ := h
    rw [Fintype.sum_eq_single a]
    · simp only [Close.Score.flag,ha,ha.1,if_true,le_refl]
    · intro c ne
      exact if_neg (fun hc => ne (unique B μ b v c a hc ha))
  · exact le_trans (le_of_eq (sum_eq_zero (fun a _ => if_neg (fun ha => h ⟨a,ha⟩))))
      (Nat.zero_le _)

def onRow (b : Board.Batch G T) (a : B.Hole μ b) (v : B.Eye μ b) :=
  B.screen μ b v ∧ (B.row (B.whole μ b a v)).1 =
    (B.row (μ.turn b.1 (B.whole μ b a v))).1

theorem split_row (b : Board.Batch G T) (a : B.Hole μ b) (v : B.Eye μ b) :
    Close.Score.flag (onRow B μ b a v) ≤ Close.Score.flag (aligned B μ b a v) + Close.Score.flag (clash B μ ⟨b,a,v⟩) := by
  by_cases h : onRow B μ b a v
  · rw [Close.Score.flag,if_pos h]
    by_cases e : aligned B μ b a v
    · rw [Close.Score.flag,if_pos e]
      exact Nat.le_add_right ..
    · have f : clash B μ ⟨b,a,v⟩ :=
        ⟨fun he => e ⟨h.1,he⟩,congrArg (fun z : (P × A) × E => (z.1.2,z.2)) h.2⟩
      rw [Close.Score.flag,if_neg e,Close.Score.flag,if_pos f,zero_add]
  · rw [Close.Score.flag,if_neg h]
    exact Nat.zero_le _

theorem rows (b : Board.Batch G T) :
    (∑ a, ∑ v, Close.Score.flag (onRow B μ b a v)) ≤ kept B μ b + incidental B μ b := by
  apply (sum_le_sum (s := univ) (fun a _ => sum_le_sum
    (s := univ) (fun v _ => split_row B μ b a v))).trans
  simp only [sum_add_distrib]
  apply Nat.add_le_add _ le_rfl
  rw [sum_comm]
  exact sum_le_sum (fun v _ => few B μ b v)

end Close.Screen
