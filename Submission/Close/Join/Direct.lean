import Submission.Close.Join.Machine

/-! A total finite codec for arbitrary markings. This version stores
both logical keys in the batch name. It provides an unconditional
end-to-end reference algorithm. Its batch count is not used to claim
the small exponent. -/
noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 8192
set_option maxRecDepth 4096
set_option maxHeartbeats 1200000
open scoped Classical
namespace Close.Color.Marking
open Close.Join Close.Join.Sheet Face.Rows Face.Rows.Table Close.Balance Finset
open Close.Tensor

variable {P A E U W G O : Type} {l J d : ℕ}
    [AddCommGroup P] [AddCommGroup A] [AddCommGroup E] [AddCommGroup U] [AddCommGroup W]
    [AddCommGroup G] [Fintype G] [Fintype P] [Fintype A] [Fintype E] [Fintype U] [Fintype W]
    (M : Marking P A E U G O)

abbrev Full (l : ℕ) (P A E U : Type) := Bundle l P A E U × Bundle l P A E U

def direct (l J : ℕ) :
    Sheet l J (High l P A) (Ax l E) (Ax l U) (Full l P A E U)
      (fun _ => Unit) (fun _ => Unit) where
  level t := M.profile J t.1 t.2
  partialRow _ := 0
  otherRow v := v.1.2.1
  receiver v := v.1.1.1
  supplier v := v.1.2.2
  recover a _ := a.1.1.2
  keep _ := true
  verify a _ := decide (M.relation a.1.1 a.1.2)

theorem direct_exact (l J : ℕ) : M.Complete (M.direct l J) := by
  constructor
  · rintro ⟨⟨x,y⟩,⟨⟩,⟨⟩⟩ h
    simp only [Sheet.accept,Sheet.src,Sheet.dst,direct,missing,visible,zero_add,
      decide_eq_true_eq,true_and] at h ⊢
    exact ⟨h,True.intro⟩
  · intro x y h
    refine ⟨⟨(x,y),(),()⟩,?_⟩
    simp [Sheet.accept,Sheet.src,Sheet.dst,direct,missing,visible,h]
  · rintro ⟨⟨x,y⟩,⟨⟩,⟨⟩⟩ ⟨⟨p,q⟩,⟨⟩,⟨⟩⟩ _ _ a b
    simp only [Sheet.src,Sheet.dst,direct,missing,visible,zero_add] at a b
    change x = p at a
    change y = q at b
    subst p q
    rfl

variable {k g b : ℕ} {D : Type} {F V : D → Type} [Fintype D] [Nonempty D]
    [∀ t, Fintype (F t)] [∀ t, Fintype (V t)] [∀ t, Nonempty (F t)] [∀ t, Nonempty (V t)]

theorem with_matrix (S : Sheet l J (High l P A) (Ax l E) (Ax l U) D F V)
    (e : M.Complete S) (hj : 0 < J) (pos : 0 < b) (hg : 0 < g)
    {X Y : Type} [Fintype X] [Fintype Y]
    (front : Transform (Ax l E × Ax l U) X) (tail : Transform (Ax l W) Y)
    (base : 1 < Fintype.card (Site l P A E)^k) :
    ∃ R, 1 < R ∧ ∀ u, Program S g R k u W := by
  obtain ⟨R,hr,hb,Q,val⟩ := M.layout.explicit_matrix pos g l J k front tail
  exact ⟨R,hr,fun u => M.native S e hj pos hg val hr hb base u⟩

theorem reference {p e t w : ℕ} [NeZero p]
    (N : Marking P A (Transform.Digits p e) (Transform.Digits p t) G O)
    (hj : 0 < J) (pos : 0 < b) (hg : 0 < g)
    (base : 1 < Fintype.card (Site l P A (Transform.Digits p e))^k) :
    ∃ R, 1 < R ∧ ∀ u, Program (N.direct l J) g R k u (Transform.Digits p w) :=
  N.with_matrix _ (N.direct_exact l J) hj pos hg
    (((Close.Tensor.Transform.digits p e).power (Fin l)).pair ((Close.Tensor.Transform.digits p t).power (Fin l)))
    ((Close.Tensor.Transform.digits p w).power (Fin l)) base

end Close.Color.Marking
