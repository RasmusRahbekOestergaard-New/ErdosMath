import Submission.Close.Outer.Charge

/-! Streaming a variable number of calls uses a single accumulator.
The repeat factor multiplies the clock, never the live storage. -/
noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 8192
set_option maxRecDepth 4096
set_option maxHeartbeats 1200000
open scoped Classical
namespace Close.Outer
open Word3 Word3.Ram BOne.Arrays Close.Choose

variable {X Y : Type} {C : Context X} {E : Context Y} {π : Y → X}
    {D : Charge X} {a b : ℕ} {M N : X → ℕ}
    {f : (x : X) → Fin (M x) → ℤ} {g : (x : X) → Fin (N x) → ℤ}

namespace Pay

theorem sum {u : (x : X) → Fin (N x) → Fin (M x) → ℤ}
    (d : Live C D) (n : NatFast C N) (m : NatFast C M)
    (hn : ∀ x, 1 ≤ N x) (hm : ∀ x, M x ≤ D.room x)
    (body : ∀ ⦃Y : Type⦄ ⦃E : Context Y⦄ ⦃π : Y → X⦄, Embeds E C π →
      ∀ j : (y : Y) → Fin (N (π y)), NatFast E (fun y => (j y).val) →
        Pay E (D.on π) a (M := M ∘ π) (fun y => u (π y) (j y))) :
    Pay C (D.repeat N) (a+3) (total u) := by
  have part : Each C (span (a+1) D.room) D.ticks u :=
    fun ⦃_ _ _⦄ e j hj => (body e j hj).widen (Nat.le_succ _)
  have job := part.sum n m (fun x => (hm x).trans (Nat.le_mul_of_pos_left _ (Nat.succ_pos a)))
  refine (job.enlarge (W := span (a+3) D.room) (L := sumCost N M D.ticks) ?_
    (fun _ => le_rfl)).factor 5 ?_
  · intro x
    have w := hm x
    simp only [Choose.span,sumSpace,Iter.area,Nat.add_mul,one_mul]
    omega
  intro x
  have w := (hm x).trans (d.enough x)
  have t := (d.pos x).trans (d.enough x)
  change M x + N x * (D.ticks x + M x + M x + 1) ≤ 5 * (N x * D.ticks x)
  refine (Nat.add_le_add (w.trans (Nat.le_mul_of_pos_left _ (hn x)))
    (Nat.mul_le_mul_left (N x) (show D.ticks x + M x + M x + 1 ≤ 4 * D.ticks x by omega))).trans_eq ?_
  ring

theorem tiny (h : Pay C (D.repeat N) a f) (s : Tiny C.n N) : Pay C D a f := by
  have q : Paid C (span a D.room) (fun x => N x * D.ticks x) f := h
  refine ⟨q.large,q.word,q.code.tiny (s.add (Tiny.const _ 1)) (fun x => ?_)⟩
  rw [Nat.mul_comm (N x),Nat.add_mul,Nat.mul_add]
  omega

theorem series {u : (x : X) → Fin (N x) → Fin (M x) → ℤ}
    (d : Live C D) (n : Width C N) (m : NatFast C M)
    (hn : ∀ x, 1 ≤ N x) (hm : ∀ x, M x ≤ D.room x)
    (body : ∀ ⦃Y : Type⦄ ⦃E : Context Y⦄ ⦃π : Y → X⦄, Embeds E C π →
      ∀ j : (y : Y) → Fin (N (π y)), NatFast E (fun y => (j y).val) →
        Pay E (D.on π) a (M := M ∘ π) (fun y => u (π y) (j y))) :
    Pay C D (a+3) (total u) :=
  (sum d n.read m hn hm body).tiny n.short.tiny

theorem scalarSum (d : Live C D) (n : NatFast C N) (w : ∀ x, N x ≤ D.room x)
    (u : (x : X) → Fin (N x) → ℤ) (r : Fill.Local C N u) :
    Pay C D 1 (M := fun _ => 1) (single (fun x => ∑ i, u x i)) := by
  have job : Scalar C (fun _ => 1) (fun x => N x+1) (fun x => ∑ i, u x i) := by
    refine scalar (L := N) ?_
    intro Y E π e
    exact Resolve.signed_sum (e.nat n) (fun t i hi => r (e.chain t) i hi)
  refine (job.enlarge (W := span 1 D.room) (L := fun x => N x+1)
    (fun x => (d.pos x).trans_eq (one_mul _).symm) (fun _ => le_rfl)).factor 2 ?_
  intro x
  rw [two_mul]
  exact Nat.add_le_add ((w x).trans (d.enough x)) ((d.pos x).trans (d.enough x))

theorem collect (h : Pay C D a f) (d : Live C D) (m : NatFast C M)
    (w : ∀ x, M x ≤ D.room x) {u : (x : X) → Fin (M x) → ℤ}
    (body : ∀ ⦃Y : Type⦄ ⦃E : Context Y⦄ ⦃π : Y → X⦄, Embeds E C π →
      Fill.Local E (M ∘ π) (fun y => f (π y)) →
      Fill.Local E (M ∘ π) (fun y => u (π y))) :
    Pay C D (a+1) (M := fun _ => 1) (single (fun x => ∑ i, u x i)) := by
  refine h.use d ?_
  intro Y E π e r
  exact scalarSum (d.pull e) (e.nat m) (fun _ => w _) _ (body e r)

end Pay
end Close.Outer
