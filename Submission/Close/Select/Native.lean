import Submission.Close.Select.Dispatch

/-! One fixed program for all depths, including the empty depth.
All input tables can contain adversarial, non-product colors. -/
noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 8192
set_option maxRecDepth 4096
set_option maxHeartbeats 1200000
open scoped Classical
namespace Close.Choose
open Close.Color Close.Join Close.Join.Sheet Close.Score
open Word3 Word3.Ram BOne.Arrays
namespace Dispatch

variable {P A E U W : Type} {l J p a b h k g c R R₁ R₂ : ℕ} [Fact p.Prime]
    [AddCommGroup P] [AddCommGroup A] [AddCommGroup E] [AddCommGroup U] [AddCommGroup W]
    [Fintype P] [Fintype A] [Fintype E] [Fintype U] [Fintype W]
    {D : Type} {F V : D → Type} [Fintype D] [Nonempty D]
    [∀ t, Fintype (F t)] [∀ t, Fintype (V t)] [∀ t, Nonempty (F t)] [∀ t, Nonempty (V t)]
    (S : Sheet l J (High l P A) (Ax l E) (Ax l U) D F V)
    (B : Coordinates p h a b (High l P A) (Ax l E) (Ax l U) (Ax l W))
    {X : Type} {C : Context X} {n : X → ℕ}

theorem space_bound {size : X → ℕ} (q : LogCount size n) (p : ℕ) [Fact p.Prime]
    (a b k R R₁ R₂ : ℕ) (W : Type) [Fintype W] :
    Bound size (fun x => space S W p a b k R R₁ R₂ (n x)) := by
  have slot (d : ℕ) := ((q.right k).right d).tiny.bound
  have block (d r z w : ℕ) :=
    (slot d).add ((slot d).add ((Bound.const size 1).add ((Bound.const size 1).add
      ((Bound.const size z).mul ((Bound.const size r).mul ((q.right k).pow w))))))
  exact ((Marking.storage_bound l P A E U W F q R k).add
    (block b R₂ 75 (lastWidth l J b P A E U W))).add
    (block a R₁ 151 (firstWidth p l J a P A E U))

def Program (W : Type) [Fintype W] [AddCommGroup W] (p : ℕ) [Fact p.Prime]
    (a b g k R R₁ R₂ u : ℕ) :=
  ∃ code : Launch.Binary, ∀ x : Sample l k u P A E U W,
    code.Computes x.size x.words (space S W p a b k R R₁ R₂ x.m)
      (time S W p a b g k R R₁ R₂ x.m) (Marking.answerAt x.L)

variable {G O : Type} [AddCommGroup G] [Fintype G] (M : Marking P A E U G O)

theorem native
    (e : M.Complete S) (witness : Faithful S) (hj : 0 < J) (pos : 0 < c) (hg : 0 < g)
    {Q : M.layout.Bundled l J g c k W R} (val : M.layout.Valid g pos Q)
    (hr : 1 < R) (hb : Layout.bank l P A E U W ^ k ≤ R)
    (front : Forms S B.frontRule k R₁) (back : Forms S B.tailRule k R₂)
    (base : 1 < Fintype.card (Site l P A E)^k) (u : ℕ) :
    Program S W p a b g k R R₁ R₂ u := by
  let X := Sample l k u P A E U W
  let area := fun x : X => space S W p a b k R R₁ R₂ x.m
  have job := run S B M e witness hj pos hg val hr hb front back
    (Sample.read_m area base) (Sample.ready area base)
  have wide : LogCount (fun x : X => x.size) Sample.m := by
    refine ((Launch.size_bound (fun x : X => x.size)).log base).of_le ?_
    intro x
    rw [x.power,Nat.log_pow base]
  exact Launch.realize (S := area) (T := fun x : X => time S W p a b g k R R₁ R₂ x.m)
    (N := fun x : X => Address.count l P A E (x.m*k))
    (f := fun x : X => Marking.answerAt x.L) (space_bound S wide p a b k R R₁ R₂ W)
    Sample.length job

include B in
theorem reference (e : M.Complete S) (witness : Faithful S)
    (hj : 0 < J) (pos : 0 < c) (hg : 0 < g)
    {Y Z : Type} [Fintype Y] [Fintype Z]
    (front : Tensor.Transform (Ax l E × Ax l U) Y) (tail : Tensor.Transform (Ax l W) Z)
    (base : 1 < Fintype.card (Site l P A E)^k) :
    ∃ R R₁ R₂, 1 < R ∧ 1 < R₁ ∧ 1 < R₂ ∧ ∀ u, Program S W p a b g k R R₁ R₂ u := by
  obtain ⟨R,hr,hb,Q,val⟩ := M.layout.explicit_matrix pos g l J k front tail
  have f := forms S B.frontRule k
  have t := forms S B.tailRule k
  exact ⟨_,_,_,hr,f.gt,t.gt,native S B M e witness hj pos hg val hr hb f t base⟩

end Dispatch
end Close.Choose
