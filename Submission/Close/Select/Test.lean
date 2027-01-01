import Submission.Close.Select.Costs

/-! Score both the previous prefix and the prospective prefix on the
actual machine. The seven additions to the scalar budget account for
subtractions, comparisons and conjunctions. -/
noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 8192
set_option maxRecDepth 4096
set_option maxHeartbeats 1200000
open scoped Classical
namespace Close.Choose
open Close.Color Close.Join Close.Join.Sheet Close.Score Word3 Word3.Rank Finset
open Word3.Ram BOne.MenuCode BOne.Arrays
namespace Coordinates

variable {p d h a b : ℕ} [Fact p.Prime] {H E U W : Type}
    [AddCommGroup H] [AddCommGroup E] [AddCommGroup U] [AddCommGroup W]
    (B : Coordinates p h a b H E U W)
variable {D : Type} {F V : D → Type} {J l k R : ℕ}
    [Fintype H] [Fintype E] [Fintype U] [Fintype W]
    [Fintype D] [∀ i, Fintype (F i)] [∀ i, Fintype (V i)]
    [∀ i, Nonempty (F i)] [∀ i, Nonempty (V i)]
    (S : Sheet l J H E U D F V)
    {A : Type} {C : Context A} {n T q : A → ℕ}
    {L : (x : A) → Grid (n x*k) H E U W}
    {u : (x : A) → Front p (n x*k) h a} {v : (x : A) → Back p (n x*k) h b}

def frontCost (R : ℕ) (n : A → ℕ) := span 151 (fun x => R^n x)
def backCost (R : ℕ) (n : A → ℕ) := span 75 (fun x => R^n x)

def frontScratch (R G k : ℕ) (n : A → ℕ) := span 151 (window R G k n)
def backScratch (R G k : ℕ) (n : A → ℕ) := span 75 (window R G k n)

theorem check_front (Q : Forms S B.frontRule k R)
    (w : Width C n) (r : Banks C (fun x => n x*k) L) (t : NatFast C T)
    (s : Loaded C (fun x => n x*k) h a u)
    (i : (x : A) → Fin (n x*k*a)) (hi : NatFast C (fun x => (i x).val))
    (m : (x : A) → Candidate p (n x*k*h)) (hm : NatFast C (fun x => serial (m x))) :
    Scalar C (frontScratch R (widthOf l J (Fin (a+1)) H E U (Blank p)) k n) (frontCost R n)
      (fun x => BOne.MenuCode.flag (B.testFront (L x) S (T x) (u x) (i x) (m x))) := by
  have next := s.replace i hi m hm
  have z := hi.add (NatFast.const C 1)
  have c := Q.resources w
  have views := Cell.compare c (B.Y_cell S Q w r t next z) (B.Y_cell S Q w r t s hi) p 6
  have same := Cell.compare c (B.E_cell S Q w r t next z) (B.E_cell S Q w r t s hi) p 6
  have far := Cell.compare c (B.D_cell S Q w r t next z) (B.D_cell S Q w r t s hi) (p^2) 6
  refine Cell.toFlag (Cell.conj c views (Cell.conj c same far)) ?_
  intro x
  unfold testFront; exact decide_eq_true_iff

theorem check_back (Q : Forms S B.tailRule k R)
    (w : Width C n) (r : Banks C (fun x => n x*k) L) (t : NatFast C T)
    (s : Loaded C (fun x => n x*k) h a u) (y : Loaded C (fun x => n x*k) h b v)
    (i : (x : A) → Fin (n x*k*b)) (hi : NatFast C (fun x => (i x).val))
    (m : (x : A) → Candidate p (n x*k*h)) (hm : NatFast C (fun x => serial (m x))) :
    Scalar C (backScratch R (widthOf l J (Fin (b+1)) H E U W) k n) (backCost R n)
      (fun x => BOne.MenuCode.flag (B.testBack (L x) (u x) S (T x) (v x) (i x) (m x))) := by
  have next := y.replace i hi m hm
  have z := hi.add (NatFast.const C 1)
  have step := Cell.compare (Q.resources w)
    (B.tail_cell S Q w r t s next z) (B.tail_cell S Q w r t s y hi) p 2
  exact step.toFlag (fun x => by unfold testBack; exact decide_eq_true_iff)

end Coordinates
end Close.Choose
