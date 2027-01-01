import Submission.Close.Outer.Round

/-! Choose a fixed surplus of field digits so that a fixed number
of rounds suffices, independently of the array contents and length.
This proof constructs the program by structural induction on that
constant, including the last branch where the outstanding mass is zero. -/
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

variable {p d n b c : ℕ} [Fact p.Prime] {H E : Type}
    [AddCommGroup H] [AddCommGroup E] [Fintype H] [Fintype E]

def retries (k r : ℕ) := r * roundRoom k 0 + 1

theorem retries_step (k r : ℕ) : retries k (r+1) = roundRoom k (retries k r) := by
  unfold retries roundRoom
  ring

theorem retry (r : ℕ) :
    ∀ {X : Type} {C : Context X} {D : Charge X} {k : ℕ} {m s w : X → ℕ}
      {u : (x : X) → Ink p (m x) (w x) H E} {v : (x : X) → Mask (m x) H E}
      (B : X → ℕ), Service C D k p H E m s → Access C m w u → Width C w →
      (∀ x, 1 ≤ w x) → (∀ x, s x ≤ D.room x) → Masked C m v →
      (∀ x, B x * 2^s x * (Fintype.card E ^ m x * w x) ≤ p^s x) →
      (∀ x, mass (v x) < B x ^ r) →
      Pay C D (retries k r) (M := size H E m) (fun x => (u x).result (v x)) := by
  induction r with
  | zero =>
    intro X C D k m s w u v B h _ _ _ _ _ _ zero
    rw [retries,zero_mul,zero_add]
    refine h.live.fill h.read h.fits ?_
    intro Y E π e i _
    refine (Fast.const _ 0).change ?_
    intro y
    have z := zero (π y)
    rw [pow_zero] at z
    have h' : v (π y) (i y) ≤ mass (v (π y)) :=
      single_le_sum (f := v (π y)) (fun _ _ => Nat.zero_le _) (mem_univ _)
    simp [Ink.result,show v (π y) (i y) = 0 by omega]
  | succ r ih =>
    intro X C D k m s w u v B h a n hw fits hv charge low
    rw [retries_step]
    refine h.round (b := retries k r) a n hw fits hv ?_
    intro Y E π e y
    refine ih (B ∘ π) (h.pull e) (a.pull e) (n.pull e) (fun _ => hw _)
      (fun _ => fits _) y (fun _ => charge _) ?_
    intro z
    have t := ((u (π z)).reduce (s (π z)) (v (π z)) (charge (π z))).trans_lt (low (π z))
    rw [pow_succ] at t
    exact lt_of_mul_lt_mul_right t (Nat.zero_le _)


variable {X Y : Type} {C : Context X} {B : Context Y} {π : Y → X}
    {D : Charge X} {m t : X → ℕ}

variable {k r : ℕ} {w s : X → ℕ} {u : (x : X) → Ink p (m x) (w x) H E}

structure Converges (D : Charge X) (p : ℕ) (H E : Type) [Fintype H] [Fintype E]
    (m s w : X → ℕ) (r : ℕ) (B : X → ℕ) : Prop where
  fits : ∀ x, s x ≤ D.room x
  small : ∀ x, B x * 2^s x * (Fintype.card E ^ m x * w x) ≤ p^s x
  initial : ∀ x, count H E (m x) < B x ^ r

theorem Service.exact {b : X → ℕ} (h : Service C D k p H E m s)
    (a : Access C m w u) (n : Width C w) (hw : ∀ x, 1 ≤ w x)
    (q : Converges D p H E m s w r b) :
    Pay C D (retries k r) (M := size H E m) (fun x => (u x).output) := by
  let v := fun x (_ : Fin (count H E (m x))) => (1:ℕ)
  have mask : Masked C m v := fun _ _ _ => Fast.const _ 1
  have init : ∀ x, mass (v x) < b x ^ r := fun x => by
    simpa [mass,v] using q.initial x
  exact (retry r b h a n hw q.fits mask q.small init).replace fun _ _ => by simp [Ink.result,v]

end Tables
end Close.Outer
