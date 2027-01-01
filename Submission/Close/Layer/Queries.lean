import Submission.Close.Layer.Inputs
import Submission.Close.Slices.Bundle

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 8192
set_option maxRecDepth 4096
set_option maxHeartbeats 1200000
open scoped Classical
namespace Close.Color.Layout
open Word3 Word3.Ram BOne.Arrays Close.Balance

variable {P A E U W V G O : Type}
    [AddCommGroup P] [AddCommGroup A] [AddCommGroup E] [AddCommGroup U] [AddCommGroup W]
    [AddCommGroup G] [Fintype G] [Fintype V] [Fintype P] [Fintype A]
    [Fintype E] [Fintype U] [Fintype W]
    {X : Type} {C : Context X}
    {n a s q : X → ℕ} {l J b R k : ℕ} (S : Layout P A E U V G O)
    (hj : 0 < J) (pos : 0 < b) (g : ℕ)
    {L : (x : X) → PackedGrid (n x) l P A E U W}
    {v : (x : X) → Fin (q x) → MatrixWord (n x) l V}
    {f : (x : X) → Cells (n x) l → Fin J}

theorem row_read {u : (x : X) → MatrixWord (n x) l V} (h : Series C (N := n) u) :
    Coordinate C (n := n) (fun x => (rows (bundleKey S.key) (u x)).1) :=
  ⟨h.map (fun t => (bundleKey S.key t).1.1.1),
    h.map (fun t => (bundleKey S.key t).1.1.2)⟩

theorem route_read (w : Width C n) (r : Read C n f)
    {u : (x : X) → MatrixWord (n x) l V} (h : Series C (N := n) u) :
    Series C (N := n) (fun x => S.directRoute hj pos g (f x) (u x)) :=
  (schedule_read hj g w r).zip (rearrange w r h) ((S.groups l J (g+l+J)).code pos)

theorem fetch_read (w : Width C n) (r : Read C n f) (table : Ready C n L)
    (receivers : AtSeries C q n v) :
    AtSeries C q n (fun x i => S.fetch hj pos g (L x) (f x) (v x i)) := by
  intro Y D π e i hi
  have u := receivers e i hi
  have w' := w.pull e
  have r' := r.pull e
  have z := (S.row_read u).turn w' r'
  have data := (table.rotate w r) e _ z
  exact (S.route_read hj pos g w' r' u).pair data.tailD

end Close.Color.Layout
