import Submission.Close.Outer.Filter

/-! The selected projection is a resident array of row codes. The
comparison tests are computed from the same projection at two lengths,
and the family of residual vectors can have arbitrary cardinality. -/
noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 8192
set_option maxRecDepth 4096
set_option maxHeartbeats 1200000
open scoped Classical
namespace Close.Outer
open Word3 Word3.Ram BOne.Arrays Close.Choose
open Word3.Rank Finset BOne.MenuCode
namespace FilterRows
variable {p d s : ℕ} [Fact p.Prime]

variable {X : Type} {C : Context X} {D : Charge X}
    {a : ℕ} {n t j : X → ℕ}
    {r : (x : X) → Plan p (n x) (t x)}
    {v : (x : X) → Cost p (n x) (t x)}

abbrev Read (C : Context X) (n t : X → ℕ)
    (r : (x : X) → Plan p (n x) (t x)) :=
  Codes C p 2 (fun x => n x+1) t r

theorem image {z : (x : X) → Dig p (n x)} (w : Width C n) (u : Read C n t r)
    (k : NatFast C j) (h : Series C z) :
    Series C (N := t) (fun x => project (r x) (j x) (z x)) := by
  have width := w.add (Width.const C 1)
  have zero : Series C (N := n) (fun _ _ => (0 : ZMod p)) := ⟨fun _ _ _ => Static.const _ _⟩
  have y : Series C (N := t) (fun x => linear (r x) (z x)) :=
    (Codes.vector u width (extra h)).zip (Codes.vector u width (extra zero)) (· - ·)
  constructor
  intro Y E π e i hi
  exact Static.ite (hi.lt (e.nat k)) (y.get e i hi) (Static.const _ 0)

def Scorer (C : Context X) (D : Charge X) (a : ℕ) (n t : X → ℕ)
    (v : (x : X) → Cost p (n x) (t x)) :=
  ∀ ⦃Y : Type⦄ ⦃E : Context Y⦄ ⦃π : Y → X⦄, Embeds E C π →
    ∀ r : (y : Y) → Plan p (n (π y)) (t (π y)), Read E (n ∘ π) (t ∘ π) r →
      ∀ j : Y → ℕ, NatFast E j →
        Pay E (D.on π) a (M := fun _ => 1) (single (fun y => (v (π y) (r y) (j y) : ℤ)))

theorem compare {f g : X → ℕ} (h : Live C D)
    (u : Pay C D a (M := fun _ => 1) (single (fun x => (f x : ℤ))))
    (w : Pay C D a (M := fun _ => 1) (single (fun x => (g x : ℤ)))) :
    Pay C D (a+(a+1)) (M := fun _ => 1)
      (single (fun x => BOne.MenuCode.flag (decide (f x*p ≤ 2*g x)))) := by
  refine u.scalarUse h ?_
  intro Y E π e x
  refine (w.pull e).scalarUse (h.pull e) ?_
  intro Z H ρ i y
  refine ((h.pull e).pull i).one ?_
  have z : Tests H (fun t => 2*(g (π (ρ t)):ℤ) < (f (π (ρ t)):ℤ)*(p:ℤ)) :=
    ((Fast.const H 2).mul y).lt ((i.value x).mul (Fast.const H p))
  have a' : Tests H (fun t => f (π (ρ t))*p ≤ 2*g (π (ρ t))) :=
    Tests.change z.not fun _ => by rw [not_lt]; norm_cast
  apply (Score.read_bit a').change
  intro t
  by_cases u' : f (π (ρ t))*p ≤ 2*g (π (ρ t)) <;>
    simp [u',Score.flag,BOne.MenuCode.flag]

def buffers (a : ℕ) := a+(a+1)+4

theorem choose (h : Live C D) (w : Width C n) (l : Width C t) (fits : ∀ x, t x ≤ D.room x)
    (prog : Scorer C D a n t v) :
    Pay C D (buffers a) (M := t) (fun x => table (select (v x))) := by
  let steps := fun x => walk (test (v x))
  have run : Schedule C p 2 (fun x => n x+1) t (span (a+(a+1)) D.room) D.ticks
      steps (fun x i => test (v x) (steps x i.val) i) := by
    refine ⟨fun _ => rfl,fun x i => Choose.advance (test (v x)) i,?_⟩
    intro Y E π e i hi u Z H ρ k m hm
    have b := e.chain k
    let old := fun z => steps (π (ρ z)) (i (ρ z)).val
    have read : Read H (n ∘ (π ∘ ρ)) (t ∘ (π ∘ ρ)) old := Codes.pull u k
    have modified := Codes.update read (fun z => i (ρ z)) (k.nat hi) hm
    have first := prog b old read _ (k.nat hi)
    have last := prog b _ modified _ ((k.nat hi).add (NatFast.const H 1))
    exact compare (p := p) (h.pull b) last first
  refine (run.run (w.add (Width.const C 1)) l).enlarge ?_ (fun _ => le_rfl)
  intro x
  have w' := fits x
  have w'' := h.pos x
  simp only [jobSpace,pickSpace,buffers,Choose.span,Nat.add_mul]
  omega

theorem call {b : ℕ} {M : X → ℕ} {f : (x : X) → Fin (M x) → ℤ}
    (h : Live C D) (w : Width C n) (l : Width C t) (fits : ∀ x, t x ≤ D.room x)
    (prog : Scorer C D a n t v)
    (body : ∀ ⦃Y : Type⦄ ⦃E : Context Y⦄ ⦃π : Y → X⦄, Embeds E C π →
      Read E (n ∘ π) (t ∘ π) (fun y => select (v (π y))) →
      Pay E (D.on π) b (M := M ∘ π) (fun y => f (π y))) :
    Pay C D (buffers a+b) f :=
  (choose h w l fits prog).use h (fun _ _ _ e read => body e ⟨read⟩)

end FilterRows
end Close.Outer
