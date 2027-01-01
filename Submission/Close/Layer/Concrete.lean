import Submission.Close.Layer.Native

/-! Direct finite construction and the compressed variant share one
machine implementation. No assumption on the rank is needed to construct
the direct program. Its rank is generally too large for the target time. -/
noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 8192
set_option maxRecDepth 4096
set_option maxHeartbeats 1200000
open scoped Classical
namespace Close.Color.Layout
open Close.Tensor Word3

variable {P A E U W V G O : Type}
    [AddCommGroup P] [AddCommGroup A] [AddCommGroup E] [AddCommGroup U] [AddCommGroup W]
    [AddCommGroup G] [Fintype G] [Fintype V] [Fintype P] [Fintype A]
    [Fintype E] [Fintype U] [Fintype W]
    {l k J b R u r : ℕ} (S : Layout P A E U V G O)
    (hj : 0 < J) (pos : 0 < b) (g : ℕ)

theorem compile_form {D : Word3.Table.Linear ℚ (Source l P A E U W)
      (S.Result l J (g+l+J) b W) (Source l P A E U W) k r}
    (h : D.Represents (fun a o b' => (S.coefficientTable l J (g+l+J) pos W a o b' : ℚ))) :
    ∃ R, 1 < R ∧ bank l P A E U W ^ k ≤ R ∧
      ∃ Q : S.Bundled l J g b k W R, S.Valid g pos Q := by
  let R := max (bank l P A E U W ^ k) (radix (Source l P A E U W)
    (S.Result l J (g+l+J) b W) (Source l P A E U W) k r)
  refine ⟨R,by unfold R radix; omega,le_max_left _ _,?_⟩
  exact integerize h (by unfold R radix; omega) (by unfold R radix; omega)
    (by unfold R radix; omega) (by unfold R radix; omega)

variable {F D : Type} [Fintype F] [Fintype D]

theorem explicit_matrix (l J k : ℕ) (front : Transform (Ax l E × Ax l U) F)
    (tail : Transform (Ax l W) D) :
    ∃ R, 1 < R ∧ bank l P A E U W ^ k ≤ R ∧
      ∃ Q : S.Bundled l J g b k W R, S.Valid g pos Q := by
  let M := S.localBlock l J (g+l+J) pos
  have h := (M.explicit front).power_correct k
  rw [M.explicit_correct front] at h
  have z := extendTail_correct tail h
  have e : withTail M.raw =
      (fun i o j => (S.coefficientTable l J (g+l+J) pos W i o j : ℚ)) :=
    S.local_eq l J (g+l+J) pos W
  rw [e] at z
  exact S.compile_form pos g z

include hj in
theorem compressed (front : Transform (Ax l E × Ax l U) F) (tail : Transform (Ax l W) D)
    {form : Word3.Table.Linear ℚ (F × (S.groups l J (g+l+J)).Segment b × Ax l A)
      ((S.groups l J (g+l+J)).Output b) (F × High l P A) k r}
    (rep : form.Represents ((S.localBlock l J (g+l+J) pos).shared front))
    (hr : 1 < R) (hb : bank l P A E U W ^ k ≤ R)
    (rank : r * Fintype.card D ^ k ≤ R)
    (out : Fintype.card (S.Result l J (g+l+J) b W) ^ k ≤ R)
    (base : 1 < Fintype.card (Site l P A E)^k)
    (draw : Key (P × A) E U → V) (u : ℕ) :
    S.Official l k u J g R W draw := by
  have hs : Fintype.card (Fin k → Source l P A E U W) ≤ R := by
    rw [Fintype.card_fun,Fintype.card_fin]
    exact (Nat.pow_le_pow_left (le_max_left _ _) _).trans hb
  obtain ⟨Q,val⟩ := S.short pos front tail form rep rank hs (by
    rw [Fintype.card_fun,Fintype.card_fin]; exact out)
  exact S.native hj pos g (Q := Q) val hr hb base draw u

include hj pos in
theorem digits_program {p e t w : ℕ} [NeZero p]
    (S : Layout P A (Transform.Digits p e) (Transform.Digits p t) V G O)
    (base : 1 < Fintype.card (Site l P A (Transform.Digits p e))^k)
    (draw : Key (P × A) (Transform.Digits p e) (Transform.Digits p t) → V) :
    ∃ R, 1 < R ∧ ∀ u, S.Official l k u J g R (Transform.Digits p w) draw := by
  obtain ⟨R,hr,hb,Q,val⟩ := S.explicit_matrix pos g l J k
    (((Close.Tensor.Transform.digits p e).power (Fin l)).pair ((Close.Tensor.Transform.digits p t).power (Fin l)))
    ((Close.Tensor.Transform.digits p w).power (Fin l))
  exact ⟨R,hr,fun u => S.native hj pos g val hr hb base draw u⟩

end Close.Color.Layout
