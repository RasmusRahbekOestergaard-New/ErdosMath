import Submission.Close.Join.Scatter

/-! Reserve a single directory for the largest batch. The insertion
loop runs only over the actual left rows of the current batch. -/
noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 8192
set_option maxRecDepth 4096
set_option maxHeartbeats 1200000
open scoped Classical
namespace Close.Join.Sheet
open Close.Color Face.Rows Face.Rows.Table BOne.Mixed BOne.Arrays Finset
open Word3 Word3.Ram

section Capacity
variable {D : Type} [Fintype D]
    (H E U W : Type) [Fintype H] [Fintype E] [Fintype U] [Fintype W]
    (F : D → Type) [∀ t, Fintype (F t)]

def rowBase := (univ.sup fun t => Fintype.card (F t)) * Fintype.card (H × E)

def stride := Nat.clog 2 (max (rowBase H E F) (Fintype.card (CodeLetter H E U W)))

def depth (d : ℕ) := stride H E U W F * d

def reserve (d : ℕ) :=
  let k := depth H E U W F d
  23 + (rowBase H E F)^d*(k+1)*(2+12*k)

theorem left_bound {d : ℕ} (t : Ax d D) : leftCount H E F t ≤ rowBase H E F ^ d := by
  unfold leftCount rowBase width
  rw [mul_pow]
  apply Nat.mul_le_mul_right
  let b := univ.sup (fun i => Fintype.card (F i))
  calc
    _ ≤ ∏ _i : Fin d, b :=
      prod_le_prod' fun i _ => le_sup (f := fun i => Fintype.card (F i)) (mem_univ (t i))
    _ = _ := by simp [b]

theorem fits (d : ℕ) :
    max (rowBase H E F) (Fintype.card (CodeLetter H E U W)) ^ d ≤ 2^depth H E U W F d := by
  rw [depth,pow_mul]
  exact Nat.pow_le_pow_left (Nat.le_pow_clog (by decide : 1 < 2) _) _

theorem capacity {X : Type} {C : Context X} {n : X → ℕ} (w : Width C n) :
    NatFast C (fun x => reserve H E U W F (n x)) := by
  have k := (w.left (stride H E U W F)).read
  exact (NatFast.const C 23).add (((w.capacity (rowBase H E F)).mul
    (k.add (.const C 1))).mul ((NatFast.const C 2).add ((NatFast.const C 12).mul k)))

end Capacity

variable {X H E U W D : Type} {F V : D → Type} {l J : ℕ}
    [AddCommGroup H] [AddCommGroup E] [AddCommGroup U] [AddCommGroup W]
    [Fintype H] [Fintype E] [Fintype U] [Fintype W]
    [Fintype D] [∀ t, Fintype (F t)] [∀ t, Fintype (V t)]
    [∀ t, Nonempty (F t)] [∀ t, Nonempty (V t)]
    (S : Sheet l J H E U D F V)
    {C : Context X} {n T : X → ℕ} {L : (x : X) → Grid (n x) H E U W}
    {t : (x : X) → Ax (n x) D}

theorem insert (w : Width C n) (r : Banks C n L) (h : Series C t) :
    Join.Left C (fun x => leftCount H E F (t x)) (fun x => depth H E U W F (n x))
      (fun x => S.leftCode (L x) (t x)) := by
  refine ⟨w.left _,(width_read F w h).mul (w.capacity (Fintype.card (H × E))),?_,?_,?_⟩
  · intro x
    exact (left_bound H E F _).trans ((Nat.pow_le_pow_left (le_max_left _ _) _).trans
      (fits H E U W F _))
  · intro Y B π e
    exact S.code_left (w.pull e) (r.pull e) (h.pull e)
  · intro x i
    exact (serial_lt _).trans_le ((Nat.pow_le_pow_left (le_max_right _ _) _).trans
      (fits H E U W F _))

def price {d : ℕ} (L : Grid d H E U W) (t : Ax d D) :=
  leftCount H E F t*(depth H E U W F d+1) +
    Join.scan (S.leftCode L t) (S.filterView L t) (S.rightCode L t)

theorem batch_run (w : Width C n) (r : Banks C n L) (h : Series C t) (p : NatFast C T) :
    Adds C (fun x => reserve H E U W F (n x)) (fun x => S.price (L x) (t x))
      (M := fun x => Requests (n x) H E) (fun x => S.batch (L x) (T x) (t x)) := by
  refine (Join.probe (S.insert w r h) (S.readers w r h p)).enlarge ?_ (fun _ => le_rfl)
  intro x
  rw [Join.slots]
  exact Nat.add_le_add_left
    (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (left_bound H E F (t x)))) _

end Close.Join.Sheet
