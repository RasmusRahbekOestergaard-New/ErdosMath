import Submission.Close.Join.Index

/-! Iterate over views, descend into the low-coordinate loop only for
passing views, and scatter once for each physical key match. -/
noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 8192
set_option maxRecDepth 4096
set_option maxHeartbeats 1200000
open scoped Classical
namespace Close.Join
open Word3 Word3.Ram BOne BOne.Arrays BOne.Interval

def hits {n : ℕ} (f : Fin n → ℕ) (q : ℕ) := population (fun i => f i = q)

def scan {n v l : ℕ} (f : Fin n → ℕ) (test : Fin v → Bool) (key : Fin v → Fin l → ℕ) :=
  ∑ t, ((if test t then (∑ j, ((hits f (key t j)).card+1)) else 0)+1)

def result {n v l m : ℕ} (f : Fin n → ℕ) (test : Fin v → Bool)
    (key : Fin v → Fin l → ℕ) (emit : Fin v → Fin l → Fin n → Fin m → ℤ) (o : Fin m) :=
  ∑ t, if test t then ∑ j, ∑ i ∈ hits f (key t j), emit t j i o else 0

variable {X Y : Type} {C : Context X} {E : Context Y} {π : Y → X}
    {N d M V L : X → ℕ} {f : (x : X) → Fin (N x) → ℕ}
    {test : (x : X) → Fin (V x) → Bool}
    {key : (x : X) → Fin (V x) → Fin (L x) → ℕ}
    {emit : (x : X) → Fin (V x) → Fin (L x) → Fin (N x) → Fin (M x) → ℤ}

structure Right (C : Context X) (N V L M : X → ℕ)
    (test : (x : X) → Fin (V x) → Bool)
    (key : (x : X) → Fin (V x) → Fin (L x) → ℕ)
    (emit : (x : X) → Fin (V x) → Fin (L x) → Fin (N x) → Fin (M x) → ℤ) : Prop where
  views : NatFast C V
  low : NatFast C L
  size : NatFast C M
  filter : ∀ ⦃Y : Type⦄ ⦃D : Context Y⦄ ⦃π : Y → X⦄, Embeds D C π →
    ∀ t : (y : Y) → Fin (V (π y)), NatFast D (fun y => (t y).val) →
      Tests D (fun y => test (π y) (t y) = true)
  look : ∀ ⦃Y : Type⦄ ⦃D : Context Y⦄ ⦃π : Y → X⦄, Embeds D C π →
    ∀ (t : (y : Y) → Fin (V (π y))) (j : (y : Y) → Fin (L (π y))),
      NatFast D (fun y => (t y).val) → NatFast D (fun y => (j y).val) →
        NatFast D (fun y => key (π y) (t y) (j y))
  write : ∀ ⦃Y : Type⦄ ⦃D : Context Y⦄ ⦃π : Y → X⦄, Embeds D C π →
    ∀ (t : (y : Y) → Fin (V (π y))) (j : (y : Y) → Fin (L (π y)))
      (i : (y : Y) → Fin (N (π y))),
      NatFast D (fun y => (t y).val) → NatFast D (fun y => (j y).val) →
      NatFast D (fun y => (i y).val) →
        Adds D (fun _ => 0) (fun _ => 1) (M := M ∘ π)
          (fun y => emit (π y) (t y) (j y) (i y))

theorem probe (a : Left C N d f) (b : Right C N V L M test key emit) :
    Adds C (Interval.words N d) (fun x => Interval.rows N d x + scan (f x) (test x) (key x))
      (M := M) (fun x => result (f x) (test x) (key x) (emit x)) := by
  refine a.use (T := fun x => scan (f x) (test x) (key x)) b.size ?_
  intro Y D π e stored
  let fee := fun y (t : Fin (V (π y))) =>
    if test (π y) t then (∑ j, ((hits (f (π y)) (key (π y) t j)).card+1)) else 0
  let vals := fun y (t : Fin (V (π y))) (o : Fin (M (π y))) =>
    if test (π y) t then
      ∑ j, ∑ i ∈ hits (f (π y)) (key (π y) t j), emit (π y) t j i o else 0
  suffices jobs : Deposit.Jobs D (fun _ => 0) (M := M ∘ π) (N := V ∘ π) fee vals from
    jobs.sum (e.nat b.views)
  intro Z F ρ p t ht
  let count := fun z (j : Fin (L (π (ρ z)))) =>
    (hits (f (π (ρ z))) (key (π (ρ z)) (t z) j)).card
  let cell := fun z (j : Fin (L (π (ρ z)))) (o : Fin (M (π (ρ z)))) =>
    ∑ i ∈ hits (f (π (ρ z))) (key (π (ρ z)) (t z) j), emit (π (ρ z)) (t z) j i o
  have start := e.chain p
  have inner : Deposit.Jobs F (fun _ => 0) (M := fun z => M (π (ρ z)))
      (N := fun z => L (π (ρ z))) count cell := by
    intro U H σ r j hj
    have emb := start.chain r
    have q := b.look emb (fun u => t (σ u)) j (r.nat ht) hj
    have look := (a.pull emb).counts (stored.pull (p.chain r)) q
    refine look.emit (M := fun u => M (π (ρ (σ u))))
      (f := fun u => emit (π (ρ (σ u))) (t (σ u)) (j u)) ?_
    intro U' H' τ sub i hi _
    exact b.write (emb.chain sub) (fun u => t (σ (τ u))) (fun u => j (τ u)) i
      (sub.nat (r.nat ht)) (sub.nat hj) hi
  exact (inner.sum (start.nat b.low)).guard (b.filter start t ht)

end Close.Join
