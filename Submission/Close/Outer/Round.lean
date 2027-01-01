import Submission.Close.Outer.Retry

/-! Select rows with the scores of the outstanding groups, install
the full projection, recompute its error vector and issue the signed
table call. A zero error is tested on the computed integer word. -/
noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 8192
set_option maxRecDepth 4096
set_option maxHeartbeats 1200000
open scoped Classical
namespace Close.Outer
open Word3 Word3.Ram BOne.Arrays Close.Choose
open Close.Color Word3.Rank Finset
namespace Tables
open FilterRows

variable {p d n b c : ℕ} [Fact p.Prime] {H E : Type}
    [AddCommGroup H] [AddCommGroup E] [Fintype H] [Fintype E]

variable {X Y : Type} {C : Context X} {B : Context Y} {π : Y → X}
    {D : Charge X} {m t : X → ℕ}

variable {k : ℕ} {s w j : X → ℕ}
    {u : (x : X) → Ink p (m x) (w x) H E}
    {r : (x : X) → Plan p (w x) (s x)}

variable {v : (x : X) → Mask (m x) H E}

def Masked (C : Context X) (m : X → ℕ) (v : (x : X) → Mask (m x) H E) :=
  Fill.Local C (size H E m) (fun x i => (v x i : ℤ))

theorem Masked.pull (h : Masked C m v) (e : Embeds B C π) :
    Masked B (m ∘ π) (fun y => v (π y)) := by intro Z A ρ g i hi; exact h (e.chain g) i hi

theorem Service.score (h : Service C D k p H E m s) (a : Access C m w u)
    (n : Width C w) (hw : ∀ x, 1 ≤ w x) (hv : Masked C m v) :
    Scorer C D (lossRoom k+1) w s (fun x => (u x).loss (s x) (v x)) := by
  intro Y B π e t ht l hl
  have z := h.pull e
  have er := z.errors (a.pull e) (n.pull e) (fun _ => hw _) ht hl
  let f := fun y (i : Fin (count H E (m (π y)))) =>
    (v (π y) i : ℤ) * ((u (π y)).error (t y) (l y) (key i) : ℤ)
  refine (er.collect (u := f) z.live z.read z.fits ?_).replace ?_
  · intro Z A ρ g x U R σ j i hi
    exact (hv (e.chain (g.chain j)) i hi).mul (x j i hi)
  · intro y _
    simp only [single,f,Ink.loss,Nat.cast_sum,Nat.cast_mul]; rfl

def roundRoom (k b : ℕ) := buffers (lossRoom k+1) + (lossRoom k + (k+(b+1)))

theorem Service.round {b : ℕ} (h : Service C D k p H E m s)
    (a : Access C m w u) (n : Width C w) (hw : ∀ x, 1 ≤ w x)
    (fits : ∀ x, s x ≤ D.room x) (hv : Masked C m v)
    (more : ∀ ⦃Y : Type⦄ ⦃B : Context Y⦄ ⦃π : Y → X⦄, Embeds B C π →
      Masked B (m ∘ π) (fun y => (u (π y)).rest (s (π y)) (v (π y))) →
      Pay B (D.on π) b (M := size H E (m ∘ π)) (fun y =>
        (u (π y)).result ((u (π y)).rest (s (π y)) (v (π y))))) :
    Pay C D (roundRoom k b) (M := size H E m) (fun x => (u x).result (v x)) := by
  refine FilterRows.call (b := lossRoom k + (k+(b+1))) h.live n h.digits fits
    (h.score a n hw hv) ?_
  intro Y B π e z
  have y := h.pull e
  have b' := a.pull e
  have er := y.errors b' (n.pull e) (fun _ => hw _) z y.digits.read
  have cur := y.start (b'.project (n.pull e) z y.digits.read)
  refine er.use (b := k+(b+1)) y.live ?_
  intro Z A ρ g r
  have eg := e.chain g
  have hz := y.live.pull g
  have other := more eg (by
    intro U R σ j i hi
    have q := (r j i hi).eq (Fast.const R 0)
    exact (Fast.ite q (Fast.const R 0) (hv (eg.chain j) i hi)).change fun x => by
      simp [Ink.rest,Ink.pending,Ink.chosen] <;> split <;> simp_all)
  refine (cur.pull g).use (b := b+1) hz ?_
  intro U R σ j here
  refine (other.pull j).map (hz.pull j) ((eg.chain j).nat h.read) (fun _ => h.fits _) ?_
  intro V L τ f later W I θ l i hi
  have d := j.chain (f.chain l)
  have zero := (r d i hi).eq (Fast.const I 0)
  have good := (hv (eg.chain d) i hi).mul (here (f.chain l) i hi)
  exact (Fast.ite zero good (later l i hi)).change fun x =>
    (u (π (ρ (σ (τ (θ x)))))).settle _ _ (i x)

end Tables
end Close.Outer
