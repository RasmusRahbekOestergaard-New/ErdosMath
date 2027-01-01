import Submission.Close.Tensor.Correction

/-! The coefficient table is now implemented by actual integer matrices.
The direct construction is finite at every choice of parameters. The
second construction accepts a verified shorter power factorization. -/
noncomputable section
open scoped Classical
namespace Close.Color.Layout
open Balance Close.Tensor Word3.IntegerTable

variable {P A E U W V G O F D : Type}
    [AddCommGroup P] [AddCommGroup A] [AddCommGroup E] [AddCommGroup U] [AddCommGroup W]
    [AddCommGroup G] [Fintype G] [Fintype V] [Fintype P] [Fintype A]
    [Fintype E] [Fintype U] [Fintype W] [Fintype F] [Fintype D]
    {l J c b R k r : ℕ} (S : Layout P A E U V G O)

abbrev SquareAt (l J c b : ℕ) (W : Type) (R : ℕ) :=
  Square (Source l P A E U W) (S.Result l J c b W) (Source l P A E U W) R

def localBlock (l J c : ℕ) (pos : 0 < b) :
    Block (Ax l P) ((S.groups l J c).Segment b) (Fin b) (Ax l A) (High l P A)
      (Ax l E × Ax l U) :=
  block (bundleKey S.key) (fun i => i.1) ((S.groups l J c).pay pos)

theorem local_eq (l J c : ℕ) (pos : 0 < b) (W : Type) [AddCommGroup W] :
    (S.localBlock l J c pos).full (Ax l W) =
      fun a o b' => (S.coefficientTable l J c pos W a o b' : ℚ) := by
  unfold localBlock
  have h := block_entry (W := Ax l W) (bundleKey S.key)
    (fun i : (S.groups l J c).Segment b => i.1) ((S.groups l J c).pay pos)
  have e : gated (bundleKey S.key) (fun i : (S.groups l J c).Segment b => i.1)
      ((S.groups l J c).pay pos) = (S.groups l J c).pay pos := (S.groups l J c).gate pos
  rw [e] at h
  exact h

theorem direct (l J c : ℕ) (pos : 0 < b)
    (front : Transform (Ax l E × Ax l U) F) (tail : Transform (Ax l W) D) :
    ∃ R, 1 < R ∧ ∃ Q : S.SquareAt l J c b W R,
      Q.Valid (fun a o b' => (S.coefficientTable l J c pos W a o b' : ℚ)) := by
  obtain ⟨R, hr, Q, hq⟩ := Block.direct_full (M := S.localBlock l J c pos)
    (front := front) (u := tail)
  rw [S.local_eq l J c pos W] at hq
  exact ⟨R, hr, Q, hq⟩

/-- No unspecified transform is required on prime-field digit vectors. -/
theorem digits {p e t w : ℕ} [NeZero p] (l J c : ℕ) (pos : 0 < b)
    (S : Layout P A (Transform.Digits p e) (Transform.Digits p t) V G O) :
    ∃ R, 1 < R ∧ ∃ Q : S.SquareAt l J c b (Transform.Digits p w) R,
      Q.Valid (fun a o b' =>
        (S.coefficientTable l J c pos (Transform.Digits p w) a o b' : ℚ)) :=
  S.direct l J c pos
    (((Transform.digits p e).power (Fin l)).pair ((Transform.digits p t).power (Fin l)))
    ((Transform.digits p w).power (Fin l))

/-- An exact decomposition at any power k can be cleared without using
the fallback rank. R covers the rank times the tail multiplicity and
the three uncompressed data widths. -/
theorem short (pos : 0 < b)
    (front : Transform (Ax l E × Ax l U) F) (tail : Transform (Ax l W) D)
    (form : Word3.Table.Linear ℚ (F × (S.groups l J c).Segment b × Ax l A)
      ((S.groups l J c).Output b) (F × High l P A) k r)
    (rep : form.Represents ((S.localBlock l J c pos).shared front))
    (hr : r * Fintype.card D ^ k ≤ R)
    (hs : Fintype.card (Fin k → Source l P A E U W) ≤ R)
    (ho : Fintype.card (Fin k → S.Result l J c b W) ≤ R) :
    ∃ Q : Square (Fin k → Source l P A E U W) (Fin k → S.Result l J c b W)
        (Fin k → Source l P A E U W) R,
      Q.Valid (Word3.Table.lift (fun a o b' => (S.coefficientTable l J c pos W a o b' : ℚ))) := by
  have h := Block.bundle (M := S.localBlock l J c pos) (front := front) (u := tail) rep
  rw [S.local_eq l J c pos W] at h
  exact integerize h (by simpa [Fintype.card_fun] using hr) hs ho hs

end Close.Color.Layout
