import Submission.Close.Layer.Split
import Submission.Close.Score.Views

/-! Retain only a suffix of the rank coordinates at once. The scalar
readout scans every output, and every discarded prefix is recomputed. -/
noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 8192
set_option maxRecDepth 4096
set_option maxHeartbeats 1200000
open scoped Classical
namespace Close.Score
open Word3 Word3.Ram Word3.IntegerTable BOne.Arrays Close.Color Close.Slices Finset

variable {X A O : Type} [Fintype A] [Fintype O] [Nonempty A] [Nonempty O]
    {C : Context X} {n i j : X → ℕ} {R k : ℕ}

def quantity (A : Type) [Fintype A] (n : X → ℕ) (x : X) := Fintype.card A ^ n x

def enumerate (A : Type) [Fintype A] (n : X → ℕ) (x : X) :=
  (numbering A (n x)).symm

theorem scan_out {u v : (x : X) → Ax (n x) O → ℤ} {S T : X → ℕ}
    (w : Width C n) (a : Access C n u)
    (job : Paid C S T (M := quantity O n)
      (fun x i => v x (enumerate O n x i))) :
    Scalar C (fun x => 1 + S x) (fun x => T x + (quantity O n x + 1))
      (fun x => ∑ z, u x z * v x z) := by
  refine job.use (W := fun _ => 1) (L := fun x => quantity O n x + 1) (NatFast.const _ 1) ?_
  intro Y E π e installed
  refine scalar (L := quantity O n ∘ π) ?_
  intro Z F ρ r
  have τ := e.chain r
  have width := w.pull τ
  let f := fun z (i : Fin (quantity O n (π (ρ z)))) =>
    u (π (ρ z)) (enumerate O n (π (ρ z)) i) * v (π (ρ z)) (enumerate O n (π (ρ z)) i)
  have ok : Fill.Local F (quantity O n ∘ (π ∘ ρ)) f := by
    intro Z' D σ h q hq
    have read := Color.unpack (A := O) (width.pull h) q hq
    exact (a (τ.chain h) _ read).mul (installed (r.chain h) q hq)
  apply (Resolve.signed_sum (width.capacity (Fintype.card O)) ok).change
  intro z
  exact (enumerate O n (π (ρ z))).sum_comp (fun q => u (π (ρ z)) q * v (π (ρ z)) q)

def window (r B k : ℕ) (m : X → ℕ) (x : X) := r*B^(m x*k)
def occupied (r B k : ℕ) (m : X → ℕ) (x : X) := 18*window r B k m x
def price (r : ℕ) (m : X → ℕ) (x : X) := 5*r^m x

def Valid (T : A → O → A → ℤ) (k R : ℕ) :=
  ∃ Q : Square (Fin k → A) (Fin k → O) (Fin k → A) R,
    Q.Valid (Table.lift (fun a c b => (T a c b : ℚ)))

theorem Valid.width {T : A → O → A → ℤ} (valid : Valid T k R) :
    Fintype.card O ^ k ≤ R := by
  obtain ⟨Q,_⟩ := valid
  simpa only [Fintype.card_fun,Fintype.card_fin] using
    Fintype.card_le_of_injective _ Q.ic.injective

theorem full (T : A → O → A → ℤ) (valid : Valid T k R) (hr : 1 < R)
    (ho : Fintype.card A ≤ Fintype.card O)
    {a b : (x : X) → Ax (n x*k) A → ℤ} {c : (x : X) → Ax (n x*k) O → ℤ}
    (wi : Width C i) (wj : Width C j) (eq : ∀ x, i x+j x = n x)
    (tail : ∀ x, j x = suffix R (Fintype.card O) k (n x))
    (ha : Access C (fun x => n x*k) a) (hb : Access C (fun x => n x*k) b)
    (hc : Access C (fun x => n x*k) c) :
    Scalar C (occupied R (Fintype.card O) k n) (price R n)
      (fun x => contraction T (a x) (c x) (b x)) := by
  have e : n = fun x => i x+j x := funext fun x => (eq x).symm
  subst n
  obtain ⟨Q,hq⟩ := valid
  let q := quantity O (depth i j k)
  have width : Width C (depth i j k) := (wi.add wj).right k
  have list : AtSeries C q (depth i j k) (fun x => enumerate O (depth i j k) x) := by
    intro Y E π e r h
    exact Color.unpack (A := O) (width.pull e) r h
  have small (x) : quantity O (depth i j k) x ≤ R^j x :=
    (Slices.fits hr (Fintype.card O) k (i x+j x)).trans (by rw [← tail x])
  have room (x) : Fintype.card A ^ depth i j k x ≤ R^j x :=
    (Nat.pow_le_pow_left ho _).trans (small x)
  have hp := Nat.zero_lt_of_lt hr
  have job := bundled T hq hp (width.capacity (Fintype.card O)) wi wj ha hb list room
  have endpass := scan_out (v := fun x => Dense.evalInt T (a x) (b x)) width hc job
  refine endpass.enlarge ?_ ?_
  · intro x
    have low := small x
    have one : 1 ≤ R^j x := Nat.one_le_pow _ _ hp
    have high : R^j x ≤ R * Fintype.card O ^ ((i x+j x)*k) :=
      (show R^j x ≤ R^suffix R (Fintype.card O) k (i x+j x) by rw [← tail x]).trans
        (overhead hr Fintype.card_pos _ _)
    simp only [occupied,window,work,q]
    simp only [quantity,depth] at low ⊢
    omega
  · intro x
    have low : quantity O (depth i j k) x ≤ R^(i x+j x) :=
      (small x).trans (Nat.pow_le_pow_right hp (Nat.le_add_left ..))
    have one : 1 ≤ R^(i x+j x) := Nat.one_le_pow _ _ hp
    have part : R^i x * quantity O (depth i j k) x ≤ R^(i x+j x) := by
      rw [Nat.pow_add]
      exact Nat.mul_le_mul_left _ (small x)
    simp only [price,cost,Nat.mul_add,← Nat.pow_add,q]
    simp only [quantity,depth] at low part ⊢
    omega

theorem scalar_run (T : A → O → A → ℤ) (valid : Valid T k R) (hr : 1 < R)
    (ho : Fintype.card A ≤ Fintype.card O)
    {a b : (x : X) → Ax (n x*k) A → ℤ} {c : (x : X) → Ax (n x*k) O → ℤ}
    (w : Width C n) (ha : Access C (fun x => n x*k) a) (hb : Access C (fun x => n x*k) b)
    (hc : Access C (fun x => n x*k) c) :
    Scalar C (occupied R (Fintype.card O) k n) (price R n)
      (fun x => contraction T (a x) (c x) (b x)) := by
  obtain ⟨wi,wj⟩ := split_width w hr (Fintype.card O) k
  exact full T valid hr ho wi wj (fun _ => first_suffix valid.width _) (fun _ => rfl) ha hb hc

end Close.Score
