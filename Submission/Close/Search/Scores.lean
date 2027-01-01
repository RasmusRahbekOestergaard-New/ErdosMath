import Submission.Close.Search.Periods
import Submission.Close.Select.Native

/-! The two score forms have the same dimensions. The view tensor
requires only padding to the output width. The input alphabet is a
factor of the output alphabet, so no separate bound on it is assumed. -/
noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 8192
set_option maxRecDepth 4096
set_option maxHeartbeats 1200000
open scoped Classical
namespace Close.Search
open Close.Color Close.Join Close.Score Close.Choose Word3

variable {H E U W Z D : Type} {F V : D → Type} {l J k R : ℕ}
    [AddCommGroup H] [AddCommGroup E] [AddCommGroup U] [AddCommGroup W]
    [Fintype H] [Fintype E] [Fintype U] [Fintype W] [Fintype Z] [Nonempty Z]
    [Fintype D] [∀ i, Fintype (F i)] [∀ i, Fintype (V i)]
    (S : Sheet l J H E U D F V) (P : Rule Z U W)

def score (eq : Bool) (a : Paint H E U W) (o : Stamp l J Z H E U W)
    (b : Paint H E U W) : ℚ := Xtable S P eq a o b

def budget (l J : ℕ) (Z H E U W : Type) [Fintype Z] [Fintype H] [Fintype E]
    [Fintype U] [Fintype W] (r : ℕ) := max 2 (max (widthOf l J Z H E U W) r)

theorem input_fits : Fintype.card (Paint H E U W) ≤ widthOf l J Z H E U W := by
  unfold widthOf Stamp; conv_rhs => rw [Fintype.card_prod]
  exact Nat.le_mul_of_pos_left _ (Fintype.card_pos (α := Pattern l J × Z))

def ScoreAt (r k : ℕ) := ∀ eq, Exact (score S P eq) k (r^k)
def Scores (r : ℕ) := ∀ eq, Short (score S P eq) r

theorem Scores.period {S : Sheet l J H E U D F V} {P : Rule Z U W}
    (h : Scores S P R) : Periodic (ScoreAt S P R) :=
  Periodic.both (R := fun b k => Exact (score S P b) k (R^k)) (fun b => (h b).period)

theorem score_forms (hk : 0 < k) (h : ScoreAt S P R k) :
    Forms S P k ((budget l J Z H E U W R)^k) := by
  let r := budget l J Z H E U W R
  have hr : 1 < r := by unfold r budget; omega
  have hi : (widthOf l J Z H E U W)^k ≤ r^k :=
    Nat.pow_le_pow_left (le_trans (le_max_left _ _) (le_max_right _ _)) k
  have ha : Fintype.card (Fin k → Paint H E U W) ≤ r^k := by
    rw [Fintype.card_fun,Fintype.card_fin]
    exact (Nat.pow_le_pow_left (input_fits (l := l) (J := J) (Z := Z)) _).trans hi
  refine ⟨fun eq => ?_,?_,gt hr hk⟩
  · obtain ⟨D,e⟩ := h eq
    refine Tensor.integerize e ?_ ha ?_ ha
    · exact Nat.pow_le_pow_left (le_trans (le_max_right _ _) (le_max_right _ _)) _
    · rw [Fintype.card_fun,Fintype.card_fin]
      exact hi
  · rw [Score.view_rank_width]
    exact max_le (gt hr hk) hi

theorem pair_scores : Scores S P (Fintype.card (Paint H E U W × Paint H E U W)) :=
  fun eq => of_factors (pairs (Xtable S P eq)) (pairs_eq _)

end Close.Search
