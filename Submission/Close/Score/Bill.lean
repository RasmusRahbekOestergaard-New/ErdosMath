import Submission.Close.Score.Visits

/-! The scorer may ignore which representations are canonical. It
counts a superset of the batches visited by the index, but no batch
having an all-zero level pattern. -/
noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 8192
set_option maxRecDepth 4096
set_option maxHeartbeats 1200000
open scoped Classical
namespace Close.Score
open Close.Color Close.Join Close.Join.Sheet Face.Rows Face.Rows.Table BOne.Mixed Finset
open Close.Physical

variable {H E U W D : Type} {F V : D → Type} {l J d : ℕ}
    [AddCommGroup H] [AddCommGroup E] [AddCommGroup U] [AddCommGroup W]
    [Fintype H] [Fintype E] [Fintype U] [Fintype W]
    (S : Sheet l J H E U D F V) (L : Grid d H E U W)
variable {Z : Type} (P : Rule Z U W) (m : Ax d Z)
variable [∀ t, Fintype (F t)] [∀ t, Fintype (V t)]
    [∀ t, Nonempty (F t)] [∀ t, Nonempty (V t)]
variable [Fintype D]

def Faithful := ∀ z : PairLetter F V, S.accept z →
  (∀ j, (S.level z.1 j).val = 0) → S.src z = S.dst z

theorem subset (h : Faithful S) (T d : ℕ) : S.agenda T d ⊆ batches S T d := by
  intro t ht
  obtain ⟨_,k,_,step⟩ := mem_filter.mp ht
  refine mem_filter.mpr ⟨mem_univ _,k,fun e => step ?_⟩
  exact fun i a v hv => h ⟨t i,a,v⟩ hv (e i)

def starts (W : Type) [Fintype W] (T d : ℕ) :=
  Fintype.card (Ax d D) + ∑ t ∈ batches S T d,
    (leftCount H E F t * (depth H E U W F d + 1) + width V t)

theorem estimate (h : Faithful S) (T : ℕ) :
    S.effort L T ≤ starts S W T d + Fintype.card E ^ d * Y S L (exactRule U W) (endMode d) T +
      X S L (exactRule U W) (endMode d) T false := by
  calc
    _ ≤ Fintype.card (Ax d D) + ∑ t ∈ batches S T d, S.price L t :=
      Nat.add_le_add_left (sum_le_sum_of_subset_of_nonneg (subset S h T d)
        (fun _ _ _ => Nat.zero_le _)) _
    _ = _ := by
      simp only [fee,sum_add_distrib,← mul_sum,starts,Y,X,add_assoc]

end Close.Score

namespace Close.Score
open Close.Physical Close.Color
variable {P A E U T I Q : Type}
    [AddCommGroup P] [AddCommGroup A] [AddCommGroup E] [AddCommGroup U]
    [Fintype I] [Fintype Q] (B : Board P A E U T I Q)
variable {G : Type} [AddCommGroup G] [AddCommGroup T] [AddCommGroup Q]
    (μ : Motion G T I Q)
variable [Fintype G] [Fintype T] [Fintype P] [Fintype A] [Fintype E] [Fintype U]
variable (gen : ℕ → AddSubgroup G) {J : ℕ}
variable {l : ℕ}

theorem level_eq_zero (hj : 0 < J) {x : G} (h : level gen J x = 0) : x = 0 := by
  have m : x ∈ chain gen 0 :=
    (level_test gen x (⟨0,hj⟩ : Fin J)).mp h.le
  simpa only [chain,AddSubgroup.mem_bot] using m

theorem measured (hj : 0 < J) (l : ℕ) :
    Faithful ((B.total μ gen J).sheet l) := by
  let M := B.mark μ gen
  let R := (B.total μ gen J).sheet l
  intro z hz zeros
  have a := (B.packed_exact μ gen J l).sound z hz
  apply Frame.unsplit
  funext j
  apply B.injective_in_orbit μ gen (a.1 j)
  have e : level gen J
      (M.label (Marking.split (R.dst z) j) - M.label (Marking.split (R.src z) j)) = 0 :=
    (congrArg Fin.val (congrFun a.2 j)).symm.trans (zeros j)
  exact (sub_eq_zero.mp (level_eq_zero gen hj e)).symm

end Close.Score
