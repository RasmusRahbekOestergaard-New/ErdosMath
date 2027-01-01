import Submission.Close.Join.Separation

/-! The record directory uses integer keys and counts only the actual
mixed-radix row sizes. Its rows do not include invalid padding codes. -/
noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 8192
set_option maxRecDepth 4096
set_option maxHeartbeats 1200000
open scoped Classical
namespace Close.Join.Sheet
open Close.Color Face.Rows Face.Rows.Table BOne.Mixed BOne.Arrays Finset

variable {H E U W D : Type} {F V : D → Type} {l J d : ℕ}
    [AddCommGroup H] [AddCommGroup E] [AddCommGroup U] [AddCommGroup W]
    [Fintype H] [Fintype E] [Fintype U] [Fintype W]
    (S : Sheet l J H E U D F V) (L : Grid d H E U W)

def site (H E : Type) [Fintype H] [Fintype E] (d : ℕ) :
    Position d H E ≃ Fin (Fintype.card (H × E)^d) where
  toFun z := numbering (H × E) d (fun i => (z.1 i,z.2 i))
  invFun n := (fun i => ((numbering (H × E) d).symm n i).1,
               fun i => ((numbering (H × E) d).symm n i).2)
  left_inv z := by simp only [Equiv.symm_apply_apply]
  right_inv v := (numbering (H × E) d).apply_symm_apply v

abbrev CodeLetter (H E U W : Type) := Row H E U × W

def serial (z : MatchKey d H E U W) :=
  (numbering (CodeLetter H E U W) d
    (fun i => (((z.1.1.1 i,z.1.1.2 i),z.1.2 i),z.2 i))).val

theorem serial_inj {z u : MatchKey d H E U W} : serial z = serial u ↔ z = u := by
  unfold serial
  rw [← Fin.ext_iff,(numbering (CodeLetter H E U W) d).injective.eq_iff]
  simp only [Prod.ext_iff,funext_iff,Prod.mk.injEq,forall_and]

theorem serial_lt (z : MatchKey d H E U W) :
    serial z < Fintype.card (CodeLetter H E U W)^d :=
  (numbering (CodeLetter H E U W) d _).isLt

variable [∀ t, Fintype (F t)] [∀ t, Fintype (V t)]
    [∀ t, Nonempty (F t)] [∀ t, Nonempty (V t)]

def leftCount (H E : Type) [Fintype H] [Fintype E] (F : D → Type)
    [∀ t, Fintype (F t)] (t : Ax d D) := width F t * Fintype.card (H × E)^d

def leftIndex (H E : Type) [Fintype H] [Fintype E] (F : D → Type)
    [∀ t, Fintype (F t)] [∀ t, Nonempty (F t)] (t : Ax d D) :
    Fin (leftCount H E F t) ≃ Family F t × Position d H E :=
  finProdFinEquiv.symm.trans ((vectors F t).prodCongr (site H E d).symm)

abbrev Low (d : ℕ) (E : Type) [Fintype E] := Fin (Fintype.card E ^ d)

def leftCode (t : Ax d D) (i : Fin (leftCount H E F t)) :=
  let p := leftIndex H E F t i
  serial (S.lhsKey L t p.1 p.2)

def filterView (t : Ax d D) (v : Fin (width V t)) : Bool :=
  decide (S.eligible L t (vectors V t v))

def rightCode (t : Ax d D) (v : Fin (width V t)) (j : Low d E) :=
  serial (S.rhsKey L t (vectors V t v) ((numbering E d).symm j))

def write (T : ℕ) (t : Ax d D) (v : Fin (width V t)) (j : Low d E)
    (i : Fin (leftCount H E F t)) :=
  let p := leftIndex H E F t i
  S.deposit L T t p.1 (vectors V t v) p.2 ((numbering E d).symm j)

def batch (T : ℕ) (t : Ax d D) :=
  Join.result (S.leftCode L t) (S.filterView L t) (S.rightCode L t) (S.write L T t)

theorem probe_eq (T : ℕ) (t : Ax d D) (v : Fin (width V t)) (j : Low d E)
    (o : Fin (Requests d H E)) :
    (∑ i ∈ Join.hits (S.leftCode L t) (S.rightCode L t v j), S.write L T t v j i o) =
    ∑ a, S.transfer L T t a (vectors V t v) ((numbering E d).symm j) o := by
  rw [Join.hits,BOne.Interval.population,sum_filter]
  let y := vectors V t v
  let low := (numbering E d).symm j
  let term := fun p : Family F t × Position d H E =>
    if S.lhsKey L t p.1 p.2 = S.rhsKey L t y low then S.deposit L T t p.1 y p.2 low o else 0
  calc
    _ = ∑ p, term p := by
      refine Fintype.sum_equiv (leftIndex H E F t) _ _ fun i => ?_
      simp only [leftCode,rightCode,write,term,y,low,serial_inj]
    _ = _ := Fintype.sum_prod_type term

theorem batch_eq (T : ℕ) (t : Ax d D) (o : Fin (Requests d H E)) :
    S.batch L T t o = ∑ a : Family F t, ∑ v : Family V t, S.pay L T (word t a v) o := by
  rw [batch,Join.result]
  conv_rhs => rw [sum_comm]
  refine Fintype.sum_equiv (vectors V t) _ _ fun v => ?_
  simp_rw [S.probe_eq,← S.one_word L T t]
  simp only [filterView,decide_eq_true_eq]
  by_cases h : S.eligible L t (vectors V t v)
  · simp only [if_pos h]
    rw [sum_comm]
    refine sum_congr rfl fun a _ => ?_
    exact (numbering E d).symm.sum_comp (fun j => S.transfer L T t a (vectors V t v) j o)
  · simp [h]

variable [Fintype D]

theorem all_eq (T : ℕ) (o : Fin (Requests d H E)) :
    ∑ t : Ax d D, S.batch L T t o = S.deduction L T o := by
  unfold deduction
  rw [← (combine d F V).sum_comp (fun z => S.pay L T z o),Fintype.sum_sigma]
  exact sum_congr rfl fun t _ => by rw [S.batch_eq,Fintype.sum_prod_type] <;> rfl

end Close.Join.Sheet
