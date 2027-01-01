import Submission.Close.Join.Decode
import Submission.BOne.OneUpdate

/-! Reassemble the source only after a key match. A rejected physical
representation emits a zero at a legal address. The multiplier is
computed from the level histogram of this batch. -/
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

theorem emit (w : Width C n) (r : Banks C n L) (h : Series C t) (p : NatFast C T)
    (v : (x : X) → Fin (width V (t x))) (j : (x : X) → Low (n x) E)
    (i : (x : X) → Fin (leftCount H E F (t x)))
    (hv : NatFast C (fun x => (v x).val)) (hj : NatFast C (fun x => (j x).val))
    (hi : NatFast C (fun x => (i x).val)) :
    Adds C (fun _ => 0) (fun _ => 1) (M := fun x => Requests (n x) H E)
      (fun x => S.write (L x) (T x) (t x) (v x) (j x) (i x)) := by
  let u := fun x => vectors V (t x) (v x)
  let y := fun x => leftIndex H E F (t x) (i x)
  let z := fun x => word (t x) (y x).1 (u x)
  have b : Series C (N := n) (fun x => pair V (t x) (u x)) := BOne.Mixed.lift V w h hv
  have a := decode (F := F) (H := H) (E := E) w h i hi
  have c : Series C z := word_read (t := t) (a := fun x => (y x).1) (v := u) a.digits b
  have code : NatFast C (fun x => (addr (S.source (z x))).val) :=
    (c.map (fun q => ((S.src q).1.1,(S.src q).2))).pack w Fintype.card_pos
      (Fintype.equivFin (Target H E))
  have left := r C.self (fun x => (y x).2) a.high a.low
  have right := r C.self (fun x => S.rhs (t x) (u x) ((numbering E _).symm (j x)))
    (b.map S.supplier) (Color.unpack (A := E) w j hj)
  have k := S.coefficient_read w h p
  have val := Fast.ite (S.useful_read w r c) (k.mul (left.a.mul right.b)) (Fast.const C 0)
  refine (single_update (M := fun x => Requests (n x) H E)
    (j := fun x => addr (S.source (z x))) code val).replace ?_
  intro x o
  by_cases ok : S.useful (L x) (z x) <;> simp [write,deposit,delta,z,y,u] at ok ⊢ <;>
    simp [ok]

theorem readers (w : Width C n) (r : Banks C n L) (h : Series C t) (p : NatFast C T) :
    Join.Right C (fun x => leftCount H E F (t x)) (fun x => width V (t x))
      (fun x => Fintype.card E ^ n x) (fun x => Requests (n x) H E)
      (fun x => S.filterView (L x) (t x)) (fun x => S.rightCode (L x) (t x))
      (fun x => S.write (L x) (T x) (t x)) := by
  refine ⟨width_read V w h,w.capacity (Fintype.card E),w.capacity (Fintype.card (Target H E)),
    ?_,?_,?_⟩
  · intro Y B π e
    exact S.view_test (w.pull e) (r.pull e) (h.pull e)
  · intro Y B π e
    exact S.code_right (w.pull e) (r.pull e) (h.pull e)
  · intro Y B π e
    exact S.emit (w.pull e) (r.pull e) (h.pull e) (e.nat p)

end Close.Join.Sheet
