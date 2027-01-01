import Submission.Close.Join.Empty

/-! The tensor contraction and the enumeration of collisions are one
program. The input consists only of the two weights and the two color
triples. The charge uses the actual number of visits and hits. -/
noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 8192
set_option maxRecDepth 4096
set_option maxHeartbeats 1200000
open scoped Classical
namespace Close.Color.Marking
open Close.Join Close.Join.Sheet Face.Rows Face.Rows.Table Close.Balance Finset
open Word3 Word3.Ram BOne.Arrays

section Sizes
variable (l : ℕ) (P A E U W : Type)
    [Fintype P] [Fintype A] [Fintype E] [Fintype U] [Fintype W]
    {D : Type} [Fintype D] (F : D → Type) [∀ t, Fintype (F t)]

def spool (d : ℕ) :=
  Address.count l P A E d + reserve (High l P A) (Ax l E) (Ax l U) (Ax l W) F d

def storage (R k m : ℕ) :=
  max (Layout.memory R (Layout.bank l P A E U W) k m) (spool l P A E U W F (m*k))

theorem spool_bound {X : Type} {size n : X → ℕ} (h : LogCount size n) :
    Bound size (fun x => spool l P A E U W F (n x)) := by
  let r := rowBase (High l P A) (Ax l E) F
  let t := stride (High l P A) (Ax l E) (Ax l U) (Ax l W) F
  have b := (h.left t).tiny.bound
  exact (h.pow (Fintype.card (Address l P A E))).add
    ((Bound.const size 23).add (((h.pow r).mul (b.add (Bound.const size 1))).mul
      ((Bound.const size 2).add ((Bound.const size 12).mul b))))

theorem storage_bound {X : Type} {size n : X → ℕ} (h : LogCount size n) (R k : ℕ) :
    Bound size (fun x => storage l P A E U W F R k (n x)) := by
  have a := (Bound.const size (20*R)).mul ((h.right k).pow (Layout.bank l P A E U W))
  refine (a.add (spool_bound l P A E U W F (h.right k))).of_le ?_
  exact fun _ => max_le (Nat.le_add_right ..) (Nat.le_add_left ..)

end Sizes

variable {P A E U W G O : Type} {l J d : ℕ}
    [AddCommGroup P] [AddCommGroup A] [AddCommGroup E] [AddCommGroup U] [AddCommGroup W]
    [AddCommGroup G] [Fintype G] [Fintype P] [Fintype A] [Fintype E] [Fintype U] [Fintype W]
    (M : Marking P A E U G O)
variable {D : Type} {F V : D → Type} [Fintype D] [Nonempty D]
    [∀ t, Fintype (F t)] [∀ t, Fintype (V t)] [∀ t, Nonempty (F t)] [∀ t, Nonempty (V t)]
    (S : Sheet l J (High l P A) (Ax l E) (Ax l U) D F V)
variable {k R b g u : ℕ}

def bill (g R k m : ℕ) (L : PackedGrid (m*k) l P A E U W) :=
  Layout.operations l J k R m + S.effort L (g*(m*k)) + 1

theorem run {X : Type} {C : Context X} {n : X → ℕ}
    {L : (x : X) → PackedGrid (n x*k) l P A E U W}
    (e : M.Complete S) (hj : 0 < J) (pos : 0 < b) (hg : 0 < g)
    {Q : M.layout.Bundled l J g b k W R}
    (val : M.layout.Valid g pos Q) (hr : 1 < R) (hb : Layout.bank l P A E U W ^ k ≤ R)
    (w : Width C n) (table : Ready C (fun x => n x*k) L) :
    Paid C (fun x => storage l P A E U W F R k (n x))
      (fun x => bill S g R k (n x) (L x))
      (M := fun x => Address.count l P A E (n x*k)) (fun x => answerAt (L x)) := by
  have h := M.layout.engine hj pos g val hr hb id w table
  have width := w.right k
  have sub := S.subtract width (banks_of_ready table) (width.left g).read h
  have full := in_place sub (unit_run width table)
  refine (full.enlarge ?_ (fun _ => le_rfl)).replace (fun _ _ => M.for_all_depths S e _ g hg _)
  intro x
  apply max_le le_rfl
  rw [Nat.add_zero]
  exact (Nat.le_add_right ..).trans (le_max_right _ _)

def Program (g R k u : ℕ) (W : Type) [AddCommGroup W] [Fintype W] :=
  ∃ p : Launch.Binary, ∀ x : Sample l k u P A E U W,
    p.Computes x.size x.words (storage l P A E U W F R k x.m)
      (bill S g R k x.m x.L) (answerAt x.L)

theorem native (e : M.Complete S) (hj : 0 < J) (pos : 0 < b) (hg : 0 < g)
    {Q : M.layout.Bundled l J g b k W R}
    (val : M.layout.Valid g pos Q) (hr : 1 < R) (hb : Layout.bank l P A E U W ^ k ≤ R)
    (base : 1 < Fintype.card (Site l P A E)^k) (u : ℕ) :
    Program S g R k u W := by
  let X := Sample l k u P A E U W
  let area := fun x : X => storage l P A E U W F R k x.m
  have job := M.run S e hj pos hg val hr hb (Sample.read_m area base) (Sample.ready area base)
  have wide : LogCount (fun x : X => x.size) Sample.m := by
    refine ((Launch.size_bound (fun x : X => x.size)).log base).of_le ?_
    intro x
    rw [x.power,Nat.log_pow base]
  exact Launch.realize (S := area) (T := fun x : X => bill S g R k x.m x.L)
    (N := fun x : X => Address.count l P A E (x.m*k))
    (f := fun x : X => answerAt x.L)
    (storage_bound l P A E U W F wide R k) Sample.length job

end Close.Color.Marking
