import Submission.Close.Length.Sizes

/-! The extra four million digits per q pay for the row-selection
loss, the Hamming weight of one residual and the shrink factor. The
bounds also apply to the very first positive padded depth. -/
noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 8192
set_option maxRecDepth 4096
set_option maxHeartbeats 1200000
open scoped Classical
namespace Close.Outer
open Word3 Word3.Ram BOne.Arrays Close.Choose
open Close.Color Close.Outer.Tables Word3.Rank Finset
namespace Length

variable {p q d τ k r : ℕ} [Fact p.Prime]

variable {H E : Type} [AddCommGroup H] [AddCommGroup E] [Fintype H] [Fintype E]

namespace Format
variable (F : Format p q H E)

include F in
theorem sites : Fintype.card (H × E) = p^full q := by
  rw [Fintype.card_prod,F.hcard,F.ecard,← pow_add,(sizes q).1]

include F in
theorem queries (d : ℕ) : count H E d = p^(d*(full q + high q)) := by
  unfold count GroupKey; rw [Fintype.card_prod,F.sites,F.hcard,← pow_add,← pow_mul,mul_comm _ d]

include F in
theorem storage (d : ℕ) : count H E d ≤ room p q d := by
  rw [F.queries,room]
  apply Nat.pow_le_pow_right (Fact.out : p.Prime).pos
  apply Nat.mul_le_mul_left
  unfold full high space
  omega

include F in
theorem start (hd : 0 < d) : count H E d < bucket p q d ^ rounds := by
  rw [F.queries,bucket,← pow_mul,mul_assoc d]
  apply (pow_lt_pow_right₀ (Fact.out : p.Prime).one_lt)
  apply Nat.mul_lt_mul_of_pos_left _ hd
  have h := F.large
  unfold full high margin rounds
  omega

include F in
theorem charge (hp : Wide p τ) (d : ℕ) :
    bucket p q d * 2^level q d * (Fintype.card E ^ d * (digits τ q d+1)) ≤ p^level q d := by
  obtain ⟨a,b⟩ := stage hp q d
  rw [F.ecard,← pow_mul,mul_comm (low q) d]
  refine (Nat.mul_le_mul (Nat.mul_le_mul_left _ a) (Nat.mul_le_mul_left _ b)).trans ?_
  have h : 1 ≤ bucket p q d := pow_pos (Fact.out : p.Prime).pos _
  calc
    _ = p^(d*low q) * bucket p q d^3 := by ring
    _ ≤ p^(d*low q) * bucket p q d^4 :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_right h (by decide))
    _ = _ := by
      rw [level,bucket,← pow_mul,← pow_add,(sizes q).2.2.1]
      congr 1
      ring

end Format

variable {X : Type} {C : Context X} {m : X → ℕ}

def raw (p q r : ℕ) (m : X → ℕ) : Charge X :=
  ⟨fun x => room p q (m x),fun x => r^m x⟩

def extended (p q r : ℕ) [Fact p.Prime] (m : X → ℕ) : Charge X :=
  (raw p q r m).repeat (fun x => batches p (m x * spare q))

def all (p q r τ : ℕ) [Fact p.Prime] (m : X → ℕ) : Charge X :=
  (extended p q r m).repeat (fun x => 2^digits τ q (m x))

theorem valid (h : Width C m) (hr : base p q ≤ r) : Live C (raw p q r m) := by
  refine ⟨(h.right _).capacity _,fun _ => pow_pos (Fact.out : p.Prime).pos _,?_⟩
  intro x
  change room p q (m x) ≤ r^m x
  rw [room,mul_comm,pow_mul]
  exact Nat.pow_le_pow_left ((Nat.pow_le_pow_right (Fact.out : p.Prime).pos
    (sizes q).2.2.2.2).trans hr) _

theorem clock (hp : Wide p τ) (q d : ℕ) :
    2^digits τ q d * (batches p (d*spare q) * base p q ^ d) ≤ p^(d*gross q) := by
  refine (Nat.mul_le_mul_right _ (bits hp q d)).trans ?_
  rw [batches_eq,base,bucket,← pow_mul,← pow_add,← pow_add]
  apply Nat.pow_le_pow_right (Fact.out : p.Prime).pos
  calc
    _ = d * (margin q + (2*spare q+time q)) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ (by unfold margin spare time gross; omega)

theorem solve (h : Service C (raw p q r m) k p H E m (fun x => m x*low q))
    (F : Format p q H E) (hp : Wide p τ) (depth : ∀ x, 0 < m x) :
    Service C (extended p q r m) (retries (k+1+3) rounds) p H E m
      (fun x => digits τ q (m x)+1) := by
  have big := h.extend (h.depth.right (spare q))
  have width := (h.depth.right (full q*τ)).add (Width.const _ 1)
  refine ⟨big.live,h.depth,width,h.fits,?_⟩
  intro Y B π e u a
  refine (big.pull e).exact (b := fun y => bucket p q (m (π y))) a
    (width.pull e) (fun _ => Nat.succ_pos _) ?_
  exact ⟨fun _ => stage_fits hp _ _,fun _ => F.charge hp _,fun _ => F.start (depth _)⟩

end Length
end Close.Outer
