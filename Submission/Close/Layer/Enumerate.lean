import Submission.Close.Layer.One

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 8192
set_option maxRecDepth 4096
set_option maxHeartbeats 1200000
open scoped Classical
namespace Close.Balance
open Word3 Word3.Ram

def sequence (d l : ℕ) (A : Type) : (Cells d l → A) ≃ (Fin (d*l) → A) where
  toFun f i := f (finProdFinEquiv.symm i)
  invFun v t := v (finProdFinEquiv t)
  left_inv f := by funext t; simp
  right_inv v := by funext i; exact congrArg v (finProdFinEquiv.apply_symm_apply i)

def number (d l J : ℕ) : (Cells d l → Fin J) ≃ Fin (J^(d*l)) :=
  (sequence d l (Fin J)).trans (Numbering.vectors (Equiv.refl _) (d*l))

theorem enumerate {X : Type} {C : Context X} {n : X → ℕ} {l J : ℕ}
    (hj : 0 < J) (w : Width C n) (i : (x : X) → Fin (J^(n x*l)))
    (hi : NatFast C (fun x => (i x).val)) :
    Read C n (l := l) (fun x => (number (n x) l J).symm (i x)) := by
  let e := Equiv.refl (Fin J)
  let f := fun x => (Numbering.vectors e (n x*l)).symm (i x)
  have h : Series C (N := fun x => n x*l) f := by
    apply Series.unpack hj e (w.right l)
    simpa only [f,Equiv.apply_symm_apply] using hi
  exact Series.chunks (m := n) (d := l) h

end Close.Balance

namespace Close.Slices
open BOne.Arrays

def layers (l J k : ℕ) {X : Type} (a s : X → ℕ) (x : X) := J^(depth a s k x * l)

def scratch (R : ℕ) {X : Type} (s q : X → ℕ) (x : X) := 7*q x + 13*R^s x

def cycles (l J k R : ℕ) {X : Type} (a s q : X → ℕ) (x : X) :=
  q x + layers l J k a s x * (cost R a s q x + 3*q x + 1)

end Close.Slices

namespace Close.Color.Layout
open Word3 Word3.Ram BOne.Arrays Close.Balance Close.Slices Face.Kernel

variable {P A E U W V G O : Type}
    [AddCommGroup P] [AddCommGroup A] [AddCommGroup E] [AddCommGroup U] [AddCommGroup W]
    [AddCommGroup G] [Fintype G] [Fintype V] [Fintype P] [Fintype A]
    [Fintype E] [Fintype U] [Fintype W]
    {X : Type} {C : Context X}
    {n a s q : X → ℕ} {l J b R k : ℕ} (S : Layout P A E U V G O)
    (hj : 0 < J) (pos : 0 < b) (g : ℕ)
variable {Q : S.Bundled l J g b k W R}
    {L : (x : X) → PackedGrid (depth a s k x) l P A E U W}
    {v : (x : X) → Fin (q x) → MatrixWord (depth a s k x) l V}
    {f : (x : X) → Cells (depth a s k x) l → Fin J}

include hj in
theorem all_layers (valid : S.Valid g pos Q) (hr : 0 < R)
    (m : NatFast C q) (i : Width C a) (j : Width C s)
    (table : Ready C (depth a s k) L) (receivers : AtSeries C q (depth a s k) v)
    (room : ∀ x, Fintype.card (Source l P A E U W) ^ depth a s k x ≤ R^s x) :
    Paid C (scratch R s q) (cycles l J k R a s q) (M := q)
      (fun x t => S.combined J g (L x) (v x t)) := by
  let h := fun x (z : Fin (layers l J k a s x)) => (number (depth a s k x) l J).symm z
  let values := fun x (z : Fin (layers l J k a s x)) (t : Fin (q x)) =>
    B (g*depth a s k x) (h x z) * S.term hj pos g (L x) (h x z) (v x t)
  have width : Width C (depth a s k) := (i.add j).right k
  have count : NatFast C (layers l J k a s) := (width.right l).capacity J
  have per : Each C (fun x => q x + work R s q x) (fun x => cost R a s q x + q x)
      (N := layers l J k a s) (M := q) values := by
    intro Y D π e z hz
    have r := Balance.enumerate (l := l) hj (width.pull e) z hz
    exact S.weighted_slice hj pos g valid hr (e.nat m) (i.pull e) (j.pull e)
      (table.pull e) (receivers.pull e) (fun _ => room _) r
  have acc := per.sum count m (fun _ => Nat.le_add_right ..)
  have ans := acc.enlarge (W := scratch R s q) (L := cycles l J k R a s q)
    (fun x => by unfold sumSpace Iter.area work scratch; dsimp only; omega)
    (fun x => by
      unfold sumCost cycles
      exact Nat.add_le_add_left (Nat.mul_le_mul_left _ (by dsimp only; omega)) _)
  apply ans.replace
  intro x t
  have eq := S.combine hj pos g (L x) (v x t)
  exact ((number (depth a s k x) l J).symm.sum_comp
    (fun f => B (g*depth a s k x) f * S.term hj pos g (L x) f (v x t))).trans eq

end Close.Color.Layout
