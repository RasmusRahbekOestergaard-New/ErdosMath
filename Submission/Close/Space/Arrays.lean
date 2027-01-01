import Submission.Close.Space.Concrete
import Submission.Close.Select.Native

/-! Fixed coordinate adapters from the physical sizes to the actual
field rows. The array dimension is l times the number of digits in one
item. The external header still contains just the volume. -/
noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 8192
set_option maxRecDepth 4096
set_option maxHeartbeats 1200000
open scoped Classical
namespace Close.Space
open Close.Physical Close.Physical.Nine Close.Color Close.Join Close.Join.Sheet
open Close.Choose Close.Choose.Dispatch Close.Tensor.Transform

variable {p m n : ℕ}

def combine {P Q : Type} [AddCommGroup P] [AddCommGroup Q]
    (x : P ≃+ Digits p m) (y : Q ≃+ Digits p n) :
    (P × Q) ≃+ Digits p (m+n) where
  toFun a i := Sum.elim (x a.1) (y a.2) (finSumFinEquiv.symm i)
  invFun w := (x.symm (fun i => w (finSumFinEquiv (.inl i))),
               y.symm (fun i => w (finSumFinEquiv (.inr i))))
  left_inv a := by simp
  right_inv a := by
    funext i
    obtain ⟨j,rfl⟩ := finSumFinEquiv.surjective i
    cases j <;> simp
  map_add' a b := by
    funext i
    obtain ⟨j,rfl⟩ := finSumFinEquiv.surjective i
    cases j <;> simp

def siteDim (a l : ℕ) :=
  l*(362954062000000000*a) + l*(260219104063000000*a) + l*(376826833937000000*a)
def fDim (a l : ℕ) := l*(247186875806000000*a)
def tDim (a l : ℕ) := l*(129639958131000000*a)

def arrays (p a l : ℕ) [Fact p.Prime] :
    Coordinates p (siteDim a l) (fDim a l) (tDim a l)
      (High l (anchor p a) (inner p a)) (Ax l (low p a)) (Ax l (front p a)) (Ax l (tail p a)) where
  pos := combine (combine (Choose.flatten (AddEquiv.refl (anchor p a)) l)
      (Choose.flatten (AddEquiv.refl (inner p a)) l)) (Choose.flatten (AddEquiv.refl (low p a)) l)
  front := Choose.flatten (AddEquiv.refl (front p a)) l
  tail := Choose.flatten (AddEquiv.refl (tail p a)) l

namespace Design
variable {T G : Type} [AddCommGroup T] [AddCommGroup G] [Fintype T] [Fintype G]
    {p a l k u g c J R R₁ R₂ : ℕ} [Fact p.Prime]
    (μ : Motion G T (Boxes (multiplicity p a)) Plane)
    (d : Design T p a) (gen : ℕ → AddSubgroup G)

abbrev book (l J : ℕ) := ((d.plane μ).total μ gen J).sheet l

def Selected (l k u J g R R₁ R₂ : ℕ) :=
  Program (d.book μ gen l J) (tail p a) p (fDim a l) (tDim a l) g k R R₁ R₂ u

theorem selected (base : Base p a l k) (hj : 0 < J) (hc : 0 < c) (hg : 0 < g) :
    ∃ R R₁ R₂, 1 < R ∧ 1 < R₁ ∧ 1 < R₂ ∧ ∀ u, d.Selected μ gen l k u J g R R₁ R₂ :=
  Dispatch.reference (d.book μ gen l J) (arrays p a l) ((d.plane μ).mark μ gen)
    ((d.plane μ).packed_exact μ gen J l) (Score.measured (d.plane μ) μ gen hj l) hj hc hg
    (((Tensor.Transform.digits p (376826833937000000*a)).power (Fin l)).pair
      ((Tensor.Transform.digits p (247186875806000000*a)).power (Fin l)))
    ((Tensor.Transform.digits p (129639958131000000*a)).power (Fin l)) base

end Design
end Close.Space
