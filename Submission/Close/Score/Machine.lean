import Submission.Close.Score.Read

/-! Both scoring calls return one exact word. The selected displacement
is never an input axis. A score is a real RAM subroutine, with room for
all output entries before the final scalar reduction. -/
noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 8192
set_option maxRecDepth 4096
set_option maxHeartbeats 1200000
open scoped Classical
namespace Close.Score
open Close.Color Close.Join Close.Join.Sheet Face.Rows Face.Rows.Table BOne.Mixed Finset
open Word3 Word3.Ram BOne.Arrays

section Direct

variable {A O : Type} [Fintype A] [Fintype O] (T : A → O → A → ℤ)

def pairs : Tensor.Factors A O A (A × A) where
  left i a := if i.1 = a then 1 else 0
  out i o := T i.1 o i.2
  right i b := if i.2 = b then 1 else 0

theorem pairs_eq : (pairs T).tensor = (fun a o b => (T a o b : ℚ)) := by
  funext a o b
  simp [Tensor.Factors.tensor,Fintype.sum_prod_type,pairs,mul_ite,ite_mul]

def rank (A O : Type) [Fintype A] [Fintype O] (k : ℕ) :=
  Tensor.radix A O A k (Fintype.card (Fin k → A × A))

theorem direct (k : ℕ) : Valid T k (rank A O k) := by
  have e := (pairs T).power_correct k
  rw [pairs_eq] at e
  exact Tensor.integerize_auto e

theorem rank_pos (A O : Type) [Fintype A] [Fintype O] (k : ℕ) : 0 < rank A O k :=
  Nat.zero_lt_of_lt (Tensor.radix_gt _ _)

end Direct

variable {H E U W Z D : Type} {F V : D → Type} {l J k R : ℕ}
    [AddCommGroup H] [AddCommGroup E] [AddCommGroup U] [AddCommGroup W]
    [Fintype H] [Fintype E] [Fintype U] [Fintype W] [Fintype Z] [Nonempty Z]
    [Fintype D] [∀ i, Fintype (F i)] [∀ i, Fintype (V i)]
    [∀ i, Nonempty (F i)] [∀ i, Nonempty (V i)]
    (S : Sheet l J H E U D F V) (P : Rule Z U W)
    {A : Type} {C : Context A} {n T : A → ℕ}
    {L : (x : A) → Grid (n x*k) H E U W} {m : (x : A) → Ax (n x*k) Z}

def Xtable (eq : Bool) : Paint H E U W → Stamp l J Z H E U W → Paint H E U W → ℤ :=
  table (stencil S P eq)

def Ytable (W Z : Type) : Unit → Stamp l J Z H E U W → Unit → ℤ :=
  table (viewMask S)

def viewRank (l J : ℕ) (Z H E U W : Type)
    [Fintype Z] [Fintype H] [Fintype E] [Fintype U] [Fintype W] (k : ℕ) :=
  rank Unit (Stamp l J Z H E U W) k

theorem Xrun (eq : Bool) (val : Valid (Xtable S P eq) k R)
    (hr : 1 < R) (w : Width C n) (r : Banks C (fun x => n x*k) L)
    (p : NatFast C T) (h : Series C m) :
    Scalar C (occupied R (Fintype.card (Stamp l J Z H E U W)) k n) (price R n)
      (fun x => (X S (L x) P (m x) (T x) eq : ℤ)) := by
  have width := w.right k
  have ho : Fintype.card (Paint H E U W) ≤ Fintype.card (Stamp l J Z H E U W) := by
    unfold Stamp
    rw [Fintype.card_prod (Close.Join.Pattern l J × Z) (Paint H E U W)]
    exact Nat.le_mul_of_pos_left _ (Fintype.card_pos (α := Close.Join.Pattern l J × Z))
  have job := scalar_run (Xtable S P eq) val hr ho w (read_left width r)
    (read_right width r) (read_out P l J width r p h)
  exact job.replace fun x _ => X_exact S (L x) P (m x) (T x) eq

theorem Yrun (w : Width C n) (r : Banks C (fun x => n x*k) L)
    (p : NatFast C T) (h : Series C m) :
    Scalar C (occupied (viewRank l J Z H E U W k) (Fintype.card (Stamp l J Z H E U W)) k n) (price (viewRank l J Z H E U W k) n)
      (fun x => (Y S (L x) P (m x) (T x) : ℤ)) := by
  have mask : Access C (fun x => n x*k) (fun x => bit (fun _ : Ax (n x*k) Unit => True)) := by
    intro Y B π e a ha
    exact Fast.const _ _
  have job := scalar_run (Ytable S W Z) (direct _ k) (Tensor.radix_gt _ _)
    (by rw [Fintype.card_unit]; exact Fintype.card_pos) w mask mask
    (read_out P l J (w.right k) r p h)
  exact job.replace fun x _ => Y_exact S (L x) P (m x) (T x)

theorem view_rank_width :
    viewRank l J Z H E U W k = max 2 (Fintype.card (Stamp l J Z H E U W) ^ k) := by
  have h : 1 ≤ Fintype.card (Stamp l J Z H E U W)^k := Nat.one_le_pow _ _ Fintype.card_pos
  simp only [viewRank,rank,Tensor.radix,Fintype.card_fun,Fintype.card_prod,
    Fintype.card_unit,Fintype.card_fin,one_mul,one_pow]
  omega

end Close.Score
