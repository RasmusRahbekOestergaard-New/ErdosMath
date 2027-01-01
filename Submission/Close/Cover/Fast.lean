import Submission.Close.Cover.Counts

/-! One test of a projection row. Its memory holds two dense
histograms of widths at most p^(M+1), and arrays indexed by the n
input positions. The final score is a single signed word. -/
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

structure Room (C : Context X) (D : Charge X) (p : ℕ) (N S M : X → ℕ) : Prop where
  live : Live C D
  n : NatFast C N
  s : Width C S
  m : Width C M
  len : ∀ x, N x ≤ D.room x
  pos : ∀ x, 1 ≤ S x
  ample : ∀ x, p^(M x+1) ≤ D.room x

namespace Room
variable (a : Room C D p N S M) (f : Digit.Available C S N p z)

theorem pull (h : Room C D p N S M) (e : Embeds E C π) :
    Room E (D.on π) p (N ∘ π) (S ∘ π) (M ∘ π) :=
  ⟨h.live.pull e,e.nat h.n,h.s.pull e,h.m.pull e,fun _ => h.len _,fun _ => h.pos _,
    fun _ => h.ample _⟩

include a in
theorem fit (x : X) : p^M x ≤ D.room x :=
  (Nat.pow_le_pow_right (Fact.out : p.Prime).pos (Nat.le_succ _)).trans (a.ample x)

include a in
theorem rows (x : X) : M x ≤ D.room x :=
  ((show M x < 2^(M x) from Nat.lt_two_pow_self).le.trans
    (Nat.pow_le_pow_left (Fact.out : p.Prime).one_lt _)).trans (a.fit x)

variable (u : FilterRows.Read C S M r) (l : NatFast C L)

include a f u l in
theorem projected :
    Digit.Available C M N p (fun x => place (z x) (r x) (L x)) := by
  intro Y E π e i hi
  exact FilterRows.image (a.s.pull e) (BOne.MenuCode.Codes.pull u e) (e.nat l) (f e i hi)

include a f u l in
theorem refined (i : (x : X) → Fin (S x)) (hi : NatFast C (fun x => (i x).val)) :
    Digit.Available C (fun x => M x+1) N p (fun x => more (z x) (r x) (L x) (i x)) := by
  intro Y E π e j hj
  have first := a.projected f u l e j hj
  have last := (f e j hj).read (fun y => i (π y)) (e.nat hi)
  exact first.append (g := fun y (_ : Fin 1) => z (π y) (j y) (i (π y)))
    ⟨fun b _ _ => last.pull b⟩ (e.nat a.m.read)

include a f u l in
theorem atDigit (i : (x : X) → Fin (S x)) (hi : NatFast C (fun x => (i x).val)) :
    Pay C D (2+(2+1)) (M := N) (fun x => delta (z x) (r x) (L x) (i x)) := by
  have left := census a.live a.n a.m a.len a.fit (a.projected f u l)
  have right := census a.live a.n (a.m.add (Width.const C 1)) a.len a.ample (a.refined f u l i hi)
  refine left.use (b := 2+1) a.live ?_
  intro Y E π e read
  refine (right.pull e).map (a.live.pull e) (e.nat a.n) (fun _ => a.len _) ?_
  intro Z A ρ g input U R σ t j hj
  exact (read (g.chain t) j hj).sub (input t j hj)

include a f u l in
theorem errors : Pay C D 8 (M := N) (fun x i => (error (z x) (r x) (L x) i : ℤ)) := by
  let body := fun x => delta (z x) (r x) (L x)
  refine (Pay.series (a := 5) (u := body) a.live a.s a.n a.pos a.len ?_).replace ?_
  · intro Y E π e i hi
    exact (a.pull e).atDigit (f.pull e) (BOne.MenuCode.Codes.pull u e) (e.nat l) i hi
  · intro x i
    exact total_eq (z x) (r x) (L x) i

include a f in
theorem scorer (h : ReadEach C N w) :
    Scorer C D 9 S M (fun x => score (z x) (M x) (w x)) := by
  intro Y E π e t ht j hj
  have k := a.pull e
  have err := k.errors (f.pull e) ht hj
  let g := fun y i => (w (π y) i : ℤ) * (error (z (π y)) (t y) (j y) i : ℤ)
  refine (err.collect k.live k.n k.len (u := g) ?_).replace ?_
  · intro Z A ρ u read U R σ v i hi
    exact Fast.mul (h (e.chain (u.chain v)) i hi) (read v i hi)
  · intro y _
    simp only [single,g,score,Nat.cast_sum,Nat.cast_mul]; rfl

end Room
end Cover
end Close.Outer
