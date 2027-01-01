import Submission.Close.Join.Read

/-! One row address decodes by division and remainder. The keys consist
of three row coordinates and the full tail test. -/
noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 8192
set_option maxRecDepth 4096
set_option maxHeartbeats 1200000
open scoped Classical
namespace Close.Join.Sheet
open Close.Color Face.Rows Face.Rows.Table BOne.Mixed BOne.Arrays Finset
open Word3 Word3.Ram

variable {X H E U W D : Type} {F V : D → Type} {l J : ℕ}
    [AddCommGroup H] [AddCommGroup E] [AddCommGroup U] [AddCommGroup W]
    [Fintype H] [Fintype E] [Fintype U] [Fintype W]
    [Fintype D] [∀ t, Fintype (F t)] [∀ t, Fintype (V t)]
    [∀ t, Nonempty (F t)] [∀ t, Nonempty (V t)]
    (S : Sheet l J H E U D F V)
    {C : Context X} {n T : X → ℕ} {L : (x : X) → Grid (n x) H E U W}
    {t : (x : X) → Ax (n x) D}

structure Decoded (C : Context X) {n : X → ℕ} (t : (x : X) → Ax (n x) D)
    (i : (x : X) → Fin (leftCount H E F (t x))) : Prop where
  digits : Series C (N := n) (fun x => pair F (t x) (leftIndex H E F (t x) (i x)).1)
  high : Series C (N := n) (fun x => (leftIndex H E F (t x) (i x)).2.1)
  low : Series C (N := n) (fun x => (leftIndex H E F (t x) (i x)).2.2)

theorem decode (w : Width C n) (h : Series C t)
    (i : (x : X) → Fin (leftCount H E F (t x))) (hi : NatFast C (fun x => (i x).val)) :
    Decoded (H := H) (E := E) (F := F) C t i := by
  have p := w.capacity (Fintype.card (H × E))
  let j : (x : X) → Fin (Fintype.card (H × E)^n x) := fun x =>
    ((finProdFinEquiv (m := width F (t x)) (n := Fintype.card (H × E)^n x)).symm (i x)).2
  have r := Color.unpack (A := H × E) w j (hi.mod p (fun _ => pow_pos Fintype.card_pos _))
  exact ⟨BOne.Mixed.lift F w h (hi.div p),r.map Prod.fst,r.map Prod.snd⟩

theorem code_left (w : Width C n) (r : Banks C n L) (h : Series C t)
    (i : (x : X) → Fin (leftCount H E F (t x))) (hi : NatFast C (fun x => (i x).val)) :
    NatFast C (fun x => S.leftCode (L x) (t x) (i x)) := by
  have p := decode (F := F) (H := H) (E := E) w h i hi
  have f := r C.self (fun x => (leftIndex H E F (t x) (i x)).2) p.high p.low
  have y := (p.high.pair p.low).pair f.leftU
  have a := y.zip p.digits (fun z m => z - S.partialRow m)
  exact (a.pair f.leftW).pack w Fintype.card_pos (Fintype.equivFin (CodeLetter H E U W))

theorem view_test (w : Width C n) (r : Banks C n L) (h : Series C t)
    (v : (x : X) → Fin (width V (t x))) (hv : NatFast C (fun x => (v x).val)) :
    Tests C (fun x => S.filterView (L x) (t x) (v x) = true) := by
  apply Tests.change (S.eligible_read (v := fun x => vectors V (t x) (v x))
    w r (BOne.Mixed.lift V w h hv))
  intro x
  simp only [filterView,decide_eq_true_eq]

theorem code_right (w : Width C n) (r : Banks C n L) (h : Series C t)
    (v : (x : X) → Fin (width V (t x))) (j : (x : X) → Low (n x) E)
    (hv : NatFast C (fun x => (v x).val)) (hj : NatFast C (fun x => (j x).val)) :
    NatFast C (fun x => S.rightCode (L x) (t x) (v x) (j x)) := by
  let u := fun x => vectors V (t x) (v x)
  have a : Series C (N := n) (fun x => pair V (t x) (u x)) := BOne.Mixed.lift V w h hv
  have o := S.old_fields r a
  have b := Color.unpack (A := E) w j hj
  have q := a.map S.supplier
  have y := r C.self (fun x => S.rhs (t x) (u x) ((numbering E _).symm (j x))) q b
  have z := a.zip ((q.pair b).pair y.rightU) (fun v p => S.otherRow v - p)
  have k := o.targetW.zip y.rightW (fun t s => t - s)
  exact (z.pair k).pack w Fintype.card_pos (Fintype.equivFin (CodeLetter H E U W))

end Close.Join.Sheet
