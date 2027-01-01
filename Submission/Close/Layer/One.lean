import Submission.Close.Layer.Queries

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 8192
set_option maxRecDepth 4096
set_option maxHeartbeats 1200000
open scoped Classical
namespace Close.Color.Layout
open Word3 Word3.Ram BOne.Arrays Close.Balance Close.Slices Face.Kernel

variable {P A E U W V G O : Type}
    [AddCommGroup P] [AddCommGroup A] [AddCommGroup E] [AddCommGroup U] [AddCommGroup W]
    [AddCommGroup G] [Fintype G] [Fintype V] [Fintype P] [Fintype A]
    [Fintype E] [Fintype U] [Fintype W]
    {X : Type} {C : Context X}
    {n a s q : X → ℕ} {l J b R k : ℕ} (S : Layout P A E U V G O)
    (hj : 0 < J) (pos : 0 < b) (g : ℕ)

abbrev Bundled (l J g b k : ℕ) (W : Type) (R : ℕ) :=
  IntegerTable.Square (Fin k → Source l P A E U W)
    (Fin k → S.Result l J (g+l+J) b W) (Fin k → Source l P A E U W) R

def Valid (g : ℕ) (pos : 0 < b) (Q : S.Bundled l J g b k W R) :=
  Q.Valid (Word3.Table.lift (fun i o j =>
    (S.coefficientTable l J (g+l+J) pos W i o j : ℚ)))

variable {Q : S.Bundled l J g b k W R}
    {L : (x : X) → PackedGrid (depth a s k x) l P A E U W}
    {v : (x : X) → Fin (q x) → MatrixWord (depth a s k x) l V}
    {f : (x : X) → Cells (depth a s k x) l → Fin J}

theorem one_slice (valid : S.Valid g pos Q) (hr : 0 < R)
    (m : NatFast C q) (i : Width C a) (j : Width C s)
    (table : Ready C (depth a s k) L) (receivers : AtSeries C q (depth a s k) v)
    (room : ∀ x, Fintype.card (Source l P A E U W) ^ depth a s k x ≤ R^s x)
    (r : Read C (depth a s k) f) :
    Paid C (work R s q) (cost R a s q) (M := q)
      (fun x t => S.term hj pos g (L x) (f x) (v x t)) := by
  have w : Width C (depth a s k) := (i.add j).right k
  have grid := table.rotate w r
  exact bundled (S.coefficientTable l J (g+l+J) pos W) (S := Q) valid hr m i j
    (grid.inputA w) (grid.inputB w) (S.fetch_read hj pos g w r table receivers) room

theorem weighted_slice (valid : S.Valid g pos Q) (hr : 0 < R)
    (m : NatFast C q) (i : Width C a) (j : Width C s)
    (table : Ready C (depth a s k) L) (receivers : AtSeries C q (depth a s k) v)
    (room : ∀ x, Fintype.card (Source l P A E U W) ^ depth a s k x ≤ R^s x)
    (r : Read C (depth a s k) f) :
    Paid C (fun x => q x + work R s q x) (fun x => cost R a s q x + q x) (M := q)
      (fun x t => B (g*depth a s k x) (f x) * S.term hj pos g (L x) (f x) (v x t)) := by
  have run := S.one_slice hj pos g valid hr m i j table receivers room r
  have weight := layer_read g ((i.add j).right k) r
  refine run.use (W := q) (L := q) m ?_
  intro Y D π e vector
  apply paid (e.nat m)
  intro Z F ρ h t ht
  exact ((e.chain h).value weight).mul (vector h t ht)

end Close.Color.Layout
