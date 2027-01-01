import Submission.Close.Cover.Score
import Submission.Close.Outer.Constant

/-! Build the two arrays that recover vector identifiers, and one
extra array per requested moment. The common reader for the projected
positions uses only the stored polynomial row codes. -/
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
open FilterRows

variable {p : ℕ} [Fact p.Prime] {X Y : Type} {C : Context X} {E : Context Y} {π : Y → X}
    {D : Charge X} {N M S L : X → ℕ} {K : ℕ}

variable {z : (x : X) → Fin (N x) → Dig p (S x)} {r : (x : X) → Plan p (S x) (M x)}
    {w : (x : X) → Fin (N x) → ℕ}

open BOne.MenuCode

structure Grid (C : Context X) (D : Charge X) (N S M : X → ℕ)
    (z : (x : X) → Fin (N x) → Dig p (S x)) (r : (x : X) → Plan p (S x) (M x)) : Prop where
  room : Room C D p N S M
  keys : Digit.Available C S N p z
  rows : FilterRows.Read C S M r
  bad : ReadEach C N (fun x => error (z x) (r x) (M x))

theorem Grid.pull (g : Grid C D N S M z r) (e : Embeds E C π) :
    Grid E (D.on π) (N ∘ π) (S ∘ π) (M ∘ π) (fun y => z (π y)) (fun y => r (π y)) :=
  ⟨g.room.pull e,g.keys.pull e,Codes.pull g.rows e,fun h => g.bad (e.chain h)⟩

structure Bank (C : Context X) (D : Charge X) (N S M : X → ℕ)
    (z : (x : X) → Fin (N x) → Dig p (S x)) (r : (x : X) → Plan p (S x) (M x))
    : Prop extends Grid C D N S M z r where
  count : ReadEach C (fun x => p^M x) (fun x => Bin.size (z x) (r x))
  value : ReadEach C (fun x => p^M x) (fun x => Bin.ids (z x) (r x))

theorem Bank.pull (g : Bank C D N S M z r) (e : Embeds E C π) :
    Bank E (D.on π) (N ∘ π) (S ∘ π) (M ∘ π) (fun y => z (π y)) (fun y => r (π y)) :=
  ⟨g.toGrid.pull e,fun h => g.count (e.chain h),fun h => g.value (e.chain h)⟩

theorem Grid.store (g : Grid C D N S M z r) (a : ReadEach C N w) :
    Pay C D 1 (M := fun x => p^M x) (fun x i => (Bin.store (z x) (r x) (w x) i:ℤ)) :=
  route g.room.live g.room.n g.room.m g.room.len g.room.fit
    (g.room.projected g.keys g.rows g.room.m.read) a

theorem Grid.install (g : Grid C D N S M z r) {f : (x : X) → Fin (L x) → ℤ}
    (body : ∀ ⦃Y : Type⦄ ⦃E : Context Y⦄ ⦃π : Y → X⦄, Embeds E C π →
      Bank E (D.on π) (N ∘ π) (S ∘ π) (M ∘ π) (fun y => z (π y)) (fun y => r (π y)) →
      Pay E (D.on π) K (M := L ∘ π) (fun y => f (π y))) :
    Pay C D (1+(1+K)) f := by
  have a := g.store (w := fun _ _ => 1) (fun _ _ _ => NatFast.const _ 1)
  have b := g.store (w := fun x i => (addr (z x i)).val)
    (fun e i hi => read_addr (g.room.s.pull e) (g.keys e i hi))
  refine a.use (b := 1+K) g.room.live ?_
  intro Y E π e nums
  refine (b.pull e).use (b := K) (g.room.live.pull e) ?_
  intro Z B ρ t ids
  exact body (e.chain t) ⟨g.pull (e.chain t),fun h => nums (t.chain h),fun h => ids h⟩

theorem Bank.name (g : Bank C D N S M z r)
    {v : (x : X) → Dig p (M x)} (u : Series C v) :
    Series C (N := S) (fun x => Bin.name (z x) (r x) (v x)) := by
  have l := read_addr g.room.m u
  have a := g.count C.self (fun x => addr (v x)) l
  have b := g.value C.self (fun x => addr (v x)) l
  exact decode (k := fun x => Bin.index (z x) (r x) (v x)) g.room.s
    ((b.div a).mod (g.room.s.capacity p) (fun _ => pow_pos (Fact.out : p.Prime).pos _))

theorem Grid.moment (g : Grid C D N S M z r) (k : ℕ) :
    Pay C D 1 (M := fun x => p^M x)
      (fun x i => (Bin.store (z x) (r x) (Bin.weight (z x) (r x) k) i : ℤ)) := by
  apply g.store
  intro Y E π e i hi
  have c : Tests E (fun y => error (z (π y)) (r (π y)) (M (π y)) (i y) = 0) := (g.bad e i hi).eq (NatFast.const _ 0)
  exact NatFast.ite (Tests.change c fun _ => Iff.rfl) (hi.pow k) (NatFast.const E 0)

end Cover
end Close.Outer
