import Submission.Close.Join.Directory
import Submission.BOne.FilterDeposits

/-! Suppress zero layers and batches which cannot contain a nondiagonal
pair. A mixed batch is still run. In particular a diagonal digit by
itself does not disqualify a batch. -/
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

def supported (b : D) :=
  ∃ (a : F b) (v : V b), S.accept ⟨b,a,v⟩

def still (b : D) :=
  ∀ (a : F b) (v : V b), S.accept ⟨b,a,v⟩ → S.src ⟨b,a,v⟩ = S.dst ⟨b,a,v⟩

def active {d : ℕ} (T : ℕ) (t : Ax d D) :=
  S.coeff T t ≠ 0 ∧ (∀ i, S.supported (t i)) ∧ ¬∀ i, S.still (t i)

def agenda (T d : ℕ) := (univ : Finset (Ax d D)).filter (S.active T)

theorem agenda_read (w : Width C n) (h : Series C t) (p : NatFast C T) :
    Tests C (fun x => t x ∈ S.agenda (T x) (n x)) := by
  have eq : Tests C (fun x => S.coeff (T x) (t x) = 0) :=
    (S.coefficient_read w h p).eq (Fast.const C 0)
  have nz := eq.not
  have live := (all_read w h S.supported).and (all_read w h S.still).not
  refine Tests.change (nz.and live) ?_
  intro x
  simp only [agenda,mem_filter,mem_univ,true_and,active,ne_eq]

theorem skipped {d : ℕ} (L : Grid d H E U W) (T : ℕ) (t : Ax d D)
    (h : ¬S.active T t) (o : Fin (Requests d H E)) : S.batch L T t o = 0 := by
  rw [S.batch_eq]
  refine sum_eq_zero fun a _ => sum_eq_zero fun v _ => ?_
  rw [pay]
  split
  · rename_i ok
    have z : S.coeff T t = 0 := by
      by_contra nz
      refine h ⟨nz,fun i => ⟨a i,v i,ok.1 i⟩,fun u => ok.2.1 ?_⟩
      exact funext fun i => u i (a i) (v i) (ok.1 i)
    change delta _ (S.coeff T t * _) o = 0
    simp [z,delta]
  · rfl

theorem output {d : ℕ} (L : Grid d H E U W) (T : ℕ) (o : Fin (Requests d H E)) :
    ∑ t ∈ S.agenda T d, S.batch L T t o = S.deduction L T o := by
  rw [agenda,sum_filter,← S.all_eq L T]
  apply sum_congr rfl
  intro t _
  by_cases h : S.active T t
  · exact if_pos h
  · rw [if_neg h,S.skipped L T t h]

def scratch (d : ℕ) := Requests d H E + reserve H E U W F d

def effort {d : ℕ} (L : Grid d H E U W) (T : ℕ) :=
  Fintype.card (Ax d D) + ∑ t ∈ S.agenda T d, S.price L t

def total {d : ℕ} (L : Grid d H E U W) (T : ℕ) :=
  Requests d H E + S.effort L T

variable [Nonempty D]

theorem accumulate (w : Width C n) (r : Banks C n L) (p : NatFast C T) :
    Adds C (fun x => reserve H E U W F (n x)) (fun x => S.effort (L x) (T x))
      (M := fun x => Requests (n x) H E) (fun x => S.deduction (L x) (T x)) := by
  have j : Deposit.All C n (fun x => reserve H E U W F (n x))
      (M := fun x => Requests (n x) H E) (fun x => S.price (L x))
      (fun x => S.batch (L x) (T x)) := by
    intro Y B π e t h
    exact S.batch_run (w.pull e) (r.pull e) h (e.nat p)
  refine (j.filter w (fun x => S.agenda (T x) (n x)) ?_).replace (fun _ _ => S.output ..)
  intro Y B π e t h
  exact S.agenda_read (w.pull e) h (e.nat p)

theorem charge (w : Width C n) (r : Banks C n L) (p : NatFast C T) :
    Paid C (fun x => Requests (n x) H E + reserve H E U W F (n x))
      (fun x => S.total (L x) (T x)) (M := fun x => Requests (n x) H E)
      (fun x => S.deduction (L x) (T x)) :=
  (S.accumulate w r p).pay (w.capacity (Fintype.card (Target H E)))

end Close.Join.Sheet
