import Submission.Close.Select.Compare

/-! The total and same-position tensors use the same axes. The view
score uses a pair of one-element axes. A fallback for these three
maps is given without any spectral assumption. -/
noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 8192
set_option maxRecDepth 4096
set_option maxHeartbeats 1200000
open scoped Classical
namespace Close.Choose
open Word3 Word3.Ram BOne.Arrays
open Close.Color Close.Join Close.Score

variable {H E U W Z D : Type} {F V : D → Type} {l J k R : ℕ}
    [AddCommGroup H] [AddCommGroup E] [AddCommGroup U] [AddCommGroup W]
    [Fintype H] [Fintype E] [Fintype U] [Fintype W] [Fintype Z] [Nonempty Z]
    [Fintype D] [∀ i, Fintype (F i)] [∀ i, Fintype (V i)]
    (S : Sheet l J H E U D F V) (P : Rule Z U W)

structure Forms (k R : ℕ) : Prop where
  x : ∀ eq, Score.Valid (Xtable S P eq) k R
  view : Score.viewRank l J Z H E U W k ≤ R
  gt : 1 < R

def directRank (l J k : ℕ) (Z H E U W : Type)
    [Fintype H] [Fintype E] [Fintype U] [Fintype W] [Fintype Z] :=
  Score.rank (Paint H E U W) (Stamp l J Z H E U W) k

theorem forms (k : ℕ) : Forms S P k (directRank l J k Z H E U W) := by
  refine ⟨fun _ => Score.direct _ _,?_,Tensor.radix_gt _ _⟩
  rw [Score.view_rank_width]
  unfold directRank Score.rank Tensor.radix
  rw [show Fintype.card (Fin k → Stamp l J Z H E U W) =
    Fintype.card (Stamp l J Z H E U W) ^ k from by rw [Fintype.card_fun,Fintype.card_fin]]
  omega

def widthOf (l J : ℕ) (Z H E U W : Type) [Fintype Z] [Fintype H] [Fintype E]
    [Fintype U] [Fintype W] := Fintype.card (Stamp l J Z H E U W)

def pool {A : Type} (R D k : ℕ) (n : A → ℕ) : Pool A :=
  ⟨window R D k n, fun x => R^n x⟩

theorem scale_power {A : Type} {C : Context A} {n : A → ℕ} {G : ℕ}
    (w : Width C n) (h : 1 < R) (k : ℕ) (g : 0 < G) : Scale C (pool R G k n) := by
  have e := Nat.zero_lt_of_lt h
  exact ⟨(NatFast.const C R).mul ((w.right k).capacity G),
    fun _ => Nat.mul_pos e (pow_pos g _), fun _ => pow_pos e _⟩

theorem Forms.resources {S : Sheet l J H E U D F V} {P : Rule Z U W}
    {A : Type} {C : Context A} {n : A → ℕ}
    (Q : Forms S P k R) (w : Width C n) :
    Scale C (pool R (widthOf l J Z H E U W) k n) :=
  scale_power w Q.gt k Fintype.card_pos

variable [∀ i, Nonempty (F i)] [∀ i, Nonempty (V i)]
    {A : Type} {C : Context A} {n T : A → ℕ}
    {L : (x : A) → Grid (n x*k) H E U W} {m : (x : A) → Ax (n x*k) Z}

theorem cellX (Q : Forms S P k R) (eq : Bool)
    (w : Width C n) (r : Sheet.Banks C (fun x => n x*k) L) (p : NatFast C T) (h : Series C m) :
    Cell C (pool R (widthOf l J Z H E U W) k n) 18 (fun x => (X S (L x) P (m x) (T x) eq : ℤ)) :=
  (Xrun S P eq (Q.x eq) Q.gt w r p h).enlarge
    (fun _ => le_rfl) (fun _ => Nat.mul_le_mul_right _ (by decide : 5 ≤ 18))

theorem cellY (Q : Forms S P k R)
    (w : Width C n) (r : Sheet.Banks C (fun x => n x*k) L) (p : NatFast C T) (h : Series C m) :
    Cell C (pool R (widthOf l J Z H E U W) k n) 18 (fun x => (Y S (L x) P (m x) (T x) : ℤ)) :=
  (Yrun S P w r p h).enlarge
    (fun _ => Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ Q.view))
    (fun _ => Nat.mul_le_mul (by decide : 5 ≤ 18) (Nat.pow_le_pow_left Q.view _))

end Close.Choose
