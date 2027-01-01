import Submission.Close.Physical.Exceptions

/-! The same compiled code evaluates the tensor and subtracts the
physical collisions. In particular, no correctness hypothesis on
the mask, the shift, the affine decoder or the histogram is needed. -/
noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 8192
set_option maxRecDepth 4096
set_option maxHeartbeats 1200000
open scoped Classical
namespace Close.Physical
open Close.Color Close.Join Close.Join.Sheet Face.Rows.Table Finset
open Close.Tensor Color.Marking
namespace Board

variable {P A E U T I Q : Type}
    [AddCommGroup P] [AddCommGroup A] [AddCommGroup E] [AddCommGroup U]
    [Fintype I] [Fintype Q] (B : Board P A E U T I Q)
variable {G : Type} [AddCommGroup G] [AddCommGroup T] [AddCommGroup Q]
    (μ : Motion G T I Q)
variable [Fintype G] [Fintype T] [Fintype P] [Fintype A] [Fintype E] [Fintype U]
variable (gen : ℕ → AddSubgroup G) {J : ℕ}
variable {l k g b r u : ℕ} {W : Type} [AddCommGroup W] [Fintype W]

theorem packed_exact (J l : ℕ) :
    (B.mark μ gen).Complete ((B.total μ gen J).sheet l) :=
  Frame.sheet_exact _ _ (B.total_exact μ gen J) l

theorem run {X : Type} {C : Word3.Ram.Context X} {n : X → ℕ}
    {L : (x : X) → PackedGrid (n x*k) l P A E U W}
    (hj : 0 < J) (pos : 0 < b) (hg : 0 < g)
    {A₀ : (B.mark μ gen).layout.Bundled l J g b k W r}
    (val : (B.mark μ gen).layout.Valid g pos A₀)
    (hr : 1 < r) (hb : Layout.bank l P A E U W ^ k ≤ r)
    (w : Word3.Ram.Width C n) (table : Ready C (fun x => n x*k) L) :
    BOne.Arrays.Paid C
      (fun x => storage l P A E U W (fun t : Ax l (B.Mode G) => Frame.Axis (B.Side μ) t)
        r k (n x))
      (fun x => bill ((B.total μ gen J).sheet l) g r k (n x) (L x))
      (M := fun x => Address.count l P A E (n x*k)) (fun x => answerAt (L x)) :=
  (B.mark μ gen).run _ (B.packed_exact μ gen J l) hj pos hg val hr hb w table

theorem fixed_rank (hj : 0 < J) (pos : 0 < b) (hg : 0 < g)
    {A₀ : (B.mark μ gen).layout.Bundled l J g b k W r}
    (val : (B.mark μ gen).layout.Valid g pos A₀)
    (hr : 1 < r) (hb : Layout.bank l P A E U W ^ k ≤ r)
    (base : 1 < Fintype.card (Site l P A E)^k) :
    Program ((B.total μ gen J).sheet l) g r k u W :=
  (B.mark μ gen).native _ (B.packed_exact μ gen J l) hj pos hg val hr hb base u

theorem compiled {p e t w : ℕ} [NeZero p]
    (A₀ : Board P A (Transform.Digits p e) (Transform.Digits p t) T I Q)
    (hj : 0 < J) (pos : 0 < b) (hg : 0 < g)
    (base : 1 < Fintype.card (Site l P A (Transform.Digits p e))^k) :
    ∃ r, 1 < r ∧ ∀ u, Program ((A₀.total μ gen J).sheet l) g r k u (Transform.Digits p w) :=
  (A₀.mark μ gen).with_matrix _ (A₀.packed_exact μ gen J l) hj pos hg
    (((Close.Tensor.Transform.digits p e).power (Fin l)).pair ((Close.Tensor.Transform.digits p t).power (Fin l)))
    ((Close.Tensor.Transform.digits p w).power (Fin l)) base

end Board
end Close.Physical
