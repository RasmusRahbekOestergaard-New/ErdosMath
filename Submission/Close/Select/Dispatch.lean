import Submission.Close.Select.Installed
import Submission.Close.Join.Machine
import Submission.Word3.QuickChoice

/-! Deterministic composition with the main multiplication, the
sparse correction and the depth-zero branch. The cost of the physical
directory is bounded before the input colors have been read. -/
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

def firstWidth (p l J a : ℕ) [Fact p.Prime] (P A E U : Type)
    [Fintype P] [Fintype A] [Fintype E] [Fintype U] :=
  widthOf l J (Fin (a+1)) (High l P A) (Ax l E) (Ax l U) (Coordinates.Blank p)
def lastWidth (l J b : ℕ) (P A E U W : Type)
    [Fintype P] [Fintype A] [Fintype E] [Fintype U] [Fintype W] :=
  widthOf l J (Fin (b+1)) (High l P A) (Ax l E) (Ax l U) (Ax l W)

def space (S : Sheet l J (High l P A) (Ax l E) (Ax l U) D F V)
    (W : Type) [Fintype W] (p : ℕ) [Fact p.Prime] (a b k R R₁ R₂ m : ℕ) :=
  Marking.storage l P A E U W F R k m +
  Coordinates.backSpace R₂ (lastWidth l J b P A E U W) k b id m +
  Coordinates.frontSpace R₁ (firstWidth p l J a P A E U) k a id m

def ticks (W : Type) [Fintype W] (p a b g k R m : ℕ) :=
  Layout.operations l J k R m +
    Coordinates.limit S (g*(m*k)) (Ax l W) p a b (m*k) + 1

def time (W : Type) [Fintype W] (p a b g k R R₁ R₂ m : ℕ) :=
  151*R₁^m + (75*R₂^m + ticks S W p a b g k R m)

theorem read_space (w : Width C n) (R k : ℕ) :
    NatFast C (fun x => Marking.storage l P A E U W F R k (n x)) := by
  have d := w.right k
  have z := (NatFast.const C (20*R)).mul (d.capacity (Layout.bank l P A E U W))
  exact z.max ((d.capacity (Fintype.card (Address l P A E))).add
    (Sheet.capacity (High l P A) (Ax l E) (Ax l U) (Ax l W) F d))

theorem ready {L : (x : X) → PackedGrid (n x) l P A E U W} (r : Banks C n L) :
    Ready C n L := by
  intro Y D π e z a
  have f := r e z a.high a.low
  exact ⟨f.a,f.b,f.leftU,f.rightU,f.targetU,f.leftW,f.rightW,f.targetW⟩

variable {G O : Type} [AddCommGroup G] [Fintype G] (M : Marking P A E U G O)

theorem run {L : (x : X) → PackedGrid (n x*k) l P A E U W}
    (e : M.Complete S) (witness : Faithful S) (hj : 0 < J) (pos : 0 < c) (hg : 0 < g)
    {Q : M.layout.Bundled l J g c k W R} (val : M.layout.Valid g pos Q)
    (hr : 1 < R) (hb : Layout.bank l P A E U W ^ k ≤ R)
    (front : Forms S B.frontRule k R₁) (back : Forms S B.tailRule k R₂)
    (w : Width C n) (table : Ready C (fun x => n x*k) L) :
    Paid C (fun x => space S W p a b k R R₁ R₂ (n x))
      (fun x => time S W p a b g k R R₁ R₂ (n x))
      (M := fun x => Address.count l P A E (n x*k)) (fun x => Marking.answerAt (L x)) := by
  let t := fun x => g*(n x*k)
  refine B.installed S front back w (banks_of_ready table) ((w.right k).left g).read
    (Z := fun x => Marking.storage l P A E U W F R k (n x))
    (Cost := fun x => ticks S W p a b g k R (n x)) (read_space w R k) ?_
  intro Y D π i live
  have job := M.run S e hj pos hg val hr hb (w.pull i)
    (L := fun y => B.selected (L (π y)) S (t (π y))) (ready live)
  refine (job.enlarge (fun _ => le_rfl) ?_).replace ?_
  · intro y
    exact Nat.add_le_add (Nat.add_le_add le_rfl (B.bound (L (π y)) S (t (π y)) witness)) le_rfl
  · intro y o
    exact B.selected_correct (L (π y)) S (t (π y)) _ _

end Dispatch
end Close.Choose
