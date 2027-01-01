import Submission.Close.Select.Compare
import Submission.BOne.SumDeposits
import Submission.BOne.Shrink

/-! Compositional charges for the outer algorithm. A constant number
of disjoint arrays is charged to space. A second invocation can use
the first result only through a RAM reader obtained by Paid.use. -/
noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 8192
set_option maxRecDepth 4096
set_option maxHeartbeats 1200000
open scoped Classical
namespace Close.Outer
open Word3 Word3.Ram BOne.Arrays Close.Choose

structure Charge (X : Type) where
  room : X → ℕ
  ticks : X → ℕ

def Charge.on {X Y : Type} (D : Charge X) (π : Y → X) : Charge Y := ⟨D.room ∘ π,D.ticks ∘ π⟩

def Charge.repeat {X : Type} (D : Charge X) (N : X → ℕ) : Charge X :=
  ⟨D.room,fun x => N x * D.ticks x⟩

structure Live {X : Type} (C : Context X) (D : Charge X) : Prop where
  read : NatFast C D.room
  pos : ∀ x, 1 ≤ D.room x
  enough : ∀ x, D.room x ≤ D.ticks x

def Pay {X : Type} (C : Context X) (D : Charge X) (a : ℕ) {M : X → ℕ}
    (f : (x : X) → Fin (M x) → ℤ) :=
  Paid C (span a D.room) D.ticks f


variable {X Y : Type} {C : Context X} {E : Context Y} {π : Y → X}
    {D : Charge X} {a b : ℕ} {M N : X → ℕ}
    {f : (x : X) → Fin (M x) → ℤ} {g : (x : X) → Fin (N x) → ℤ}

theorem Live.pull (h : Live C D) (e : Embeds E C π) : Live E (D.on π) :=
  ⟨e.nat h.read,fun _ => h.pos _,fun _ => h.enough _⟩

theorem Live.repeat (h : Live C D) (hn : ∀ x, 1 ≤ N x) : Live C (D.repeat N) :=
  ⟨h.read,h.pos,fun x => (h.enough x).trans (Nat.le_mul_of_pos_left _ (hn x))⟩

theorem Live.buffers (h : Live C D) (a : ℕ) : NatFast C (span a D.room) :=
  (NatFast.const _ _).mul h.read

theorem Live.fill (h : Live C D) (hm : NatFast C M) (w : ∀ x, M x ≤ D.room x)
    (data : Fill.Local C M f) : Pay C D 1 f :=
  (paid hm data).enlarge (fun x => (w x).trans_eq (one_mul _).symm)
    (fun x => (w x).trans (h.enough x))

theorem Live.one (h : Live C D) {v : X → ℤ} (u : Fast C v) :
    Pay C D 1 (M := fun _ => 1) (single v) :=
  h.fill (.const _ 1) h.pos (fun e _ _ => e.value u)

namespace Pay

theorem pull (h : Pay C D a f) (e : Embeds E C π) :
    Pay E (D.on π) a (M := M ∘ π) (fun y => f (π y)) := Paid.pull h e

theorem replace {j : (x : X) → Fin (M x) → ℤ} (h : Pay C D a f)
    (p : ∀ x i, f x i = j x i) : Pay C D a j := Paid.replace h p

theorem widen (h : Pay C D a f) (p : a ≤ b) : Pay C D b f :=
  Paid.enlarge h (fun _ => Nat.mul_le_mul_right _ p) (fun _ => le_rfl)

theorem reprice {L : Charge X} (h : Pay C D a f)
    (u : ∀ x, D.room x ≤ L.room x) (v : ∀ x, D.ticks x ≤ L.ticks x) :
    Pay C L a f := Paid.enlarge h (fun x => Nat.mul_le_mul_left _ (u x)) v

theorem use (h : Pay C D a f) (d : Live C D)
    (next : ∀ ⦃Y : Type⦄ ⦃E : Context Y⦄ ⦃π : Y → X⦄, Embeds E C π →
      Fill.Local E (M ∘ π) (fun y => f (π y)) →
      Pay E (D.on π) b (M := N ∘ π) (fun y => g (π y))) :
    Pay C D (a+b) g := by
  have job := Paid.use h (L := D.ticks) (d.buffers b) next
  exact (job.enlarge (W := span (a+b) D.room) (L := fun x => D.ticks x+D.ticks x)
    (fun x => by simp [Choose.span,add_mul,add_comm])
    (fun _ => le_rfl)).factor 2 (fun _ => (two_mul _).symm.le)

theorem map (h : Pay C D a f) (d : Live C D) (hn : NatFast C N)
    (w : ∀ x, N x ≤ D.room x)
    (next : ∀ ⦃Y : Type⦄ ⦃E : Context Y⦄ ⦃π : Y → X⦄, Embeds E C π →
      Fill.Local E (M ∘ π) (fun y => f (π y)) →
      Fill.Local E (N ∘ π) (fun y => g (π y))) :
    Pay C D (a+1) g :=
  h.use d (fun _ _ _ e t => (d.pull e).fill (e.nat hn) (fun _ => w _) (next e t))

theorem scalarUse {v : X → ℤ}
    (h : Pay C D a (M := fun _ => 1) (single v)) (d : Live C D)
    (next : ∀ ⦃Y : Type⦄ ⦃E : Context Y⦄ ⦃π : Y → X⦄, Embeds E C π →
      Fast E (v ∘ π) → Pay E (D.on π) b (M := N ∘ π) (fun y => g (π y))) :
    Pay C D (a+b) g :=
  h.use d fun _ _ _ e t => next e (BOne.Arrays.one (a := v ∘ _) t)

end Pay
end Close.Outer
