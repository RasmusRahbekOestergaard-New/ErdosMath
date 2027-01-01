import Submission.Close.Select.Test

/-! Compile the two greedy loops. The stored values are serial menu
indices. Loop counters and repeated scans of the polynomial menu
contribute the polylogarithmic factors in Paid. -/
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

def frontSpace (R G k a : ℕ) (n : A → ℕ) :=
  jobSpace (frontScratch R G k n) (fun x => n x*k*a)
def backSpace (R G k b : ℕ) (n : A → ℕ) :=
  jobSpace (backScratch R G k n) (fun x => n x*k*b)

theorem space_front (w : Width C n) (R G k a : ℕ) : NatFast C (frontSpace R G k a n) := by
  have c := ((w.right k).right a).read
  exact c.add (c.add ((NatFast.const _ 1).add ((NatFast.const _ 1).add
    ((NatFast.const _ 151).mul ((NatFast.const C R).mul ((w.right k).capacity G))))))

theorem space_back (w : Width C n) (R G k b : ℕ) : NatFast C (backSpace R G k b n) := by
  have c := ((w.right k).right b).read
  exact c.add (c.add ((NatFast.const _ 1).add ((NatFast.const _ 1).add
    ((NatFast.const _ 75).mul ((NatFast.const C R).mul ((w.right k).capacity G))))))

theorem code_front (Q : Forms S B.frontRule k R)
    (w : Width C n) (r : Banks C (fun x => n x*k) L) (t : NatFast C T) :
    Paid C (frontSpace R (widthOf l J (Fin (a+1)) H E U (Blank p)) k a n) (frontCost R n) (M := fun x => n x*k*a)
      (fun x => BOne.MenuCode.table (B.chooseFront (L x) S (T x))) := by
  let test := fun x => B.testFront (L x) S (T x)
  have plan : Schedule C p 2 (length h (fun x => n x*k)) (fun x => n x*k*a)
      (frontScratch R (widthOf l J (Fin (a+1)) H E U (Blank p)) k n) (frontCost R n) (fun x => walk (test x))
      (fun x i => test x (walk (test x) i.val) i) := by
    refine ⟨fun _ => rfl,fun x i => Choose.advance (test x) i,?_⟩
    intro Y E π e i hi z Z F ρ g m hm
    have f := e.chain g
    exact B.check_front S Q (w.pull f) (r.pull f) (f.nat t)
      (u := fun x => walk (test (π (ρ x))) (i (ρ x)).val) (Codes.pull z g)
      (fun x => i (ρ x)) (g.nat hi) m hm
  exact plan.run (((w.right k).right h).add (Width.const C 1)) ((w.right k).right a)

theorem code_back (Q : Forms S B.tailRule k R)
    (w : Width C n) (r : Banks C (fun x => n x*k) L) (t : NatFast C T)
    (s : Loaded C (fun x => n x*k) h a u) :
    Paid C (backSpace R (widthOf l J (Fin (b+1)) H E U W) k b n) (backCost R n) (M := fun x => n x*k*b)
      (fun x => BOne.MenuCode.table (B.chooseBack (L x) (u x) S (T x))) := by
  let test := fun x => B.testBack (L x) (u x) S (T x)
  have plan : Schedule C p 2 (length h (fun x => n x*k)) (fun x => n x*k*b)
      (backScratch R (widthOf l J (Fin (b+1)) H E U W) k n) (backCost R n) (fun x => walk (test x))
      (fun x i => test x (walk (test x) i.val) i) := by
    refine ⟨fun _ => rfl,fun x i => Choose.advance (test x) i,?_⟩
    intro Y E π e i hi z Z F ρ g m hm
    have f := e.chain g
    exact B.check_back S Q (w.pull f) (r.pull f) (f.nat t) (s.pull f)
      (v := fun x => walk (test (π (ρ x))) (i (ρ x)).val) (Codes.pull z g)
      (fun x => i (ρ x)) (g.nat hi) m hm
  exact plan.run (((w.right k).right h).add (Width.const C 1)) ((w.right k).right b)

end Coordinates
end Close.Choose
