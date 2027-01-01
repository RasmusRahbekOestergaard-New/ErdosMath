import Submission.Close.Digit.OriginalRead

/-! A dense histogram is built by one scatter per input record.
Identical records are kept with their full multiplicity. -/
noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 8192
set_option maxRecDepth 4096
set_option maxHeartbeats 1200000
open scoped Classical
namespace Close.Outer
open Word3 Word3.Ram BOne.Arrays Close.Choose
open Close.Outer.Tables Word3.Rank Finset
namespace Cover

variable {p : ℕ} [Fact p.Prime] {X Y : Type} {C : Context X} {E : Context Y} {π : Y → X}
    {D : Charge X} {N M S L : X → ℕ} {K : ℕ}

def bins {n m : ℕ} (z : Fin n → Fin m) (w : Fin n → ℕ) (i : Fin m) :=
  ∑ j, if i = z j then w j else 0

def Indexed (C : Context X) (N M : X → ℕ) (z : (x : X) → Fin (N x) → Fin (M x)) :=
  ReadEach C N (fun x i => (z x i).val)

theorem histogram (h : Live C D) (n : NatFast C N) (m : NatFast C M)
    (hn : ∀ x, N x ≤ D.room x) (hm : ∀ x, M x ≤ D.room x)
    {z : (x : X) → Fin (N x) → Fin (M x)} (u : Indexed C N M z)
    {w : (x : X) → Fin (N x) → ℕ} (v : ReadEach C N w) :
    Pay C D 1 (M := M) (fun x i => (bins (z x) (w x) i : ℤ)) := by
  let row := fun x i => delta (z x i) (w x i)
  let fee := fun x (_ : Fin (N x)) => 1
  have work : Deposit.Jobs C (fun _ => 0) (M := M) fee row := by
    intro Y E π e i hi
    exact single_update (j := fun y => z (π y) (i y)) (u e i hi) (v e i hi)
  have job := ((work.sum n).pay m).factor (L := D.ticks) 3 (by
    intro x
    simp only [Deposit.feeSum,fee,sum_const,card_univ,Fintype.card_fin,smul_eq_mul]
    have hi := (hn x).trans (h.enough x)
    have hj := (hm x).trans (h.enough x)
    omega)
  refine (job.enlarge (W := span 1 D.room) (L := D.ticks) ?_ (fun _ => le_rfl)).replace ?_
  · intro x
    simpa only [band,add_zero,Choose.span,one_mul] using hm x
  · intro x i
    simp [BOne.Arrays.total,row,BOne.Arrays.delta,bins]

def addr {p m : ℕ} [Fact p.Prime] (v : Dig p m) := Numbering.labels p m v

theorem addr_eq {m : ℕ} (u v : Dig p m) : addr u = addr v ↔ u = v :=
  (Numbering.labels p m).injective.eq_iff

theorem read_addr (m : Width C M) {v : (x : X) → Dig p (M x)} (u : Series C v) :
    NatFast C (fun x => (addr (v x)).val) :=
  u.pack m (Fact.out : p.Prime).pos (ZMod.finEquiv p).toEquiv.symm

theorem decode (m : Width C M) {k : (x : X) → Fin (p^M x)}
    (h : NatFast C (fun x => (k x).val)) :
    Series C (N := M) (fun x => (Numbering.labels p (M x)).symm (k x)) := by
  apply Series.unpack (Fact.out : p.Prime).pos (ZMod.finEquiv p).toEquiv.symm m
  simpa only [Numbering.labels,Equiv.apply_symm_apply] using h

theorem route (h : Live C D) (n : NatFast C N) (m : Width C M)
    (hn : ∀ x, N x ≤ D.room x) (hm : ∀ x, p^M x ≤ D.room x)
    {z : (x : X) → Fin (N x) → Dig p (M x)} (u : Digit.Available C M N p z)
    {w : (x : X) → Fin (N x) → ℕ} (v : ReadEach C N w) :
    Pay C D 1 (M := fun x => p^M x) (fun x i => (bins (addr ∘ z x) (w x) i : ℤ)) :=
  histogram h n (m.capacity p) hn hm (z := fun x => addr ∘ z x)
    (fun e i hi => read_addr (m.pull e) (u e i hi)) v

end Cover
end Close.Outer
