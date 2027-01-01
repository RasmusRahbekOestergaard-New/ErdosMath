import Submission.Close.Layer.Reader

/-! Uniform compiled implementation of the mixed table. The displayed
memory includes both accumulator copies, all live suffix banks and the
decoded output. Input and fixed program addresses are accounted separately. -/
noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 8192
set_option maxRecDepth 4096
set_option maxHeartbeats 1200000
open scoped Classical
namespace Close.Color.Layout
open Word3 Word3.Ram BOne.Arrays

variable {P A E U W V G O : Type}
    [AddCommGroup P] [AddCommGroup A] [AddCommGroup E] [AddCommGroup U] [AddCommGroup W]
    [AddCommGroup G] [Fintype G] [Fintype V] [Fintype P] [Fintype A]
    [Fintype E] [Fintype U] [Fintype W]
    {l k J b R u : ℕ} (S : Layout P A E U V G O)
    (hj : 0 < J) (pos : 0 < b) (g : ℕ)

def Official (l k u J g R : ℕ) (W : Type) [AddCommGroup W] [Fintype W]
    (draw : Key (P × A) E U → V) :=
  ∃ p : Launch.Binary, ∀ x : Sample l k u P A E U W,
    p.Computes x.size x.words (x.space R) (x.steps J R) (S.mixedTable J g draw x.L)

include hj in
theorem native {Q : S.Bundled l J g b k W R}
    (valid : S.Valid g pos Q) (hr : 1 < R) (hb : bank l P A E U W ^ k ≤ R)
    (base : 1 < Fintype.card (Site l P A E)^k)
    (draw : Key (P × A) E U → V) (u : ℕ) :
    S.Official l k u J g R W draw := by
  let X := Sample l k u P A E U W
  let area : X → ℕ := fun x => x.space R
  have job := S.engine hj pos g valid hr hb draw
    (Sample.read_m area base) (Sample.ready area base)
  exact Launch.realize (S := area) (T := fun x : X => x.steps J R)
    (N := fun x : X => Address.count l P A E (x.m*k))
    (f := fun x : X => S.mixedTable J g draw x.L)
    (Sample.space_bound R base) Sample.length job

theorem mixed_correct (J : ℕ) (draw : Key (P × A) E U → V)
    (inv : Function.RightInverse draw S.key) (x : Sample l k u P A E U W) (ht : 0 < g*(x.m*k))
    (a : MatrixWord (x.m*k) l V → Label (x.m*k) l P A E U)
    (t : Ax (x.m*k) (Address l P A E)) :
    S.mixedTable J g draw x.L (numbering _ _ t) -
      S.correction x.L J (g*(x.m*k)) a (Address.receiver draw x.L t) =
      x.L.answer (Address.point t) (Address.right t) := by
  obtain ⟨row,col⟩ := Address.decode S.key draw inv x.L t
  have h := S.subtract (J := J) g x.L ht a (Address.receiver draw x.L t)
    (by rw [row])
  rw [row,col] at h
  simpa only [mixedTable,Address.list,Equiv.symm_apply_apply] using h

theorem physical_space (p : Launch.Binary) (x : Sample l k u P A E U W) (R : ℕ) :
    p.space x.words (x.space R) = 3*p.code.length + p.offset + 1 + 8*x.size +
      20*R*(bank l P A E U W)^(x.m*k) := by
  rw [Launch.Binary.space,Launch.Binary.base,x.length,Sample.space,memory]
  omega

end Close.Color.Layout
