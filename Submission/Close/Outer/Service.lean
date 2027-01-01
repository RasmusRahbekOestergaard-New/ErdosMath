import Submission.Close.Outer.Groups

/-! The interface consists of a reusable program proof, valid for
all embeddings of a live context, including contexts extended by a
trial projection or a group mask. -/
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

variable {X Y : Type} {C : Context X} {B : Context Y} {π : Y → X}
    {D : Charge X} {m t : X → ℕ}

structure Visit (C : Context X) (m t : X → ℕ) (u : (x : X) → Ink p (m x) (t x) H E)
    (z : (x : X) → Loc (m x) H E) : Prop where
  left : Series C (N := t) (fun x => (u x).left (z x))
  right : Series C (N := t) (fun x => (u x).right (z x))
  target : Series C (N := t) (fun x => (u x).target (z x))
  f : Fast C (fun x => (u x).f (z x))
  g : Fast C (fun x => (u x).g (z x))

def Access (C : Context X) (m t : X → ℕ) (u : (x : X) → Ink p (m x) (t x) H E) :=
  ∀ ⦃Y : Type⦄ ⦃B : Context Y⦄ ⦃π : Y → X⦄, Embeds B C π →
    ∀ z : (y : Y) → Loc (m (π y)) H E, Series B (N := m ∘ π) z →
      Visit B (m ∘ π) (t ∘ π) (fun y => u (π y)) z

abbrev size (H E : Type) [Fintype H] [Fintype E] (m : X → ℕ) :=
  fun x => count H E (m x)

structure Service (C : Context X) (D : Charge X) (k p : ℕ) [Fact p.Prime]
    (H E : Type) [AddCommGroup H] [AddCommGroup E] [Fintype H] [Fintype E]
    (m t : X → ℕ) : Prop where
  live : Live C D
  depth : Width C m
  digits : Width C t
  fits : ∀ x, count H E (m x) ≤ D.room x
  run : ∀ ⦃Y : Type⦄ ⦃B : Context Y⦄ ⦃π : Y → X⦄, Embeds B C π →
    ∀ u : (y : Y) → Ink p (m (π y)) (t (π y)) H E,
      Access B (m ∘ π) (t ∘ π) u →
      Pay B (D.on π) k (M := size H E (m ∘ π)) (fun y => (u y).output)

variable {k : ℕ} {u : (x : X) → Ink p (m x) (t x) H E}

theorem Access.pull (h : Access C m t u) (e : Embeds B C π) :
    Access B (m ∘ π) (t ∘ π) (fun y => u (π y)) :=
  fun ⦃_ _ _⦄ i => h (e.chain i)

theorem Service.pull (h : Service C D k p H E m t) (e : Embeds B C π) :
    Service B (D.on π) k p H E (m ∘ π) (t ∘ π) :=
  ⟨h.live.pull e,h.depth.pull e,h.digits.pull e,fun _ => h.fits _,
    fun ⦃_ _ _⦄ i => h.run (e.chain i)⟩

theorem Service.read (h : Service C D k p H E m t) : NatFast C (size H E m) :=
  h.depth.capacity _

theorem Service.start (h : Service C D k p H E m t) (a : Access C m t u) :
    Pay C D k (M := size H E m) (fun x => (u x).output) :=
  h.run C.self u a

theorem read_dest (w : Width C m) (q : (x : X) → Fin (count H E (m x)))
    (hq : NatFast C (fun x => (q x).val)) :
    Series C (N := m) (fun x => dest (key (q x))) :=
  (unpack (A := GroupKey H E) w q hq).map Prod.fst

end Tables
end Close.Outer
