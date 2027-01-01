import Submission.Close.Join.Records

/-! Physical reads of both mixed-radix alphabets. They have a common
batch digit, so reassembly never looks up an array of possible pairs. -/
noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 8192
set_option maxRecDepth 4096
set_option maxHeartbeats 1200000
open scoped Classical
namespace Close.Join.Sheet
open Close.Color Face.Rows Face.Rows.Table BOne.Mixed BOne.Arrays Finset
open Word3 Word3.Ram

variable {X H E U W D : Type} {F V : D → Type} {l J : ℕ}
    [AddCommGroup H] [AddCommGroup E] [AddCommGroup U] [AddCommGroup W]
    [Fintype H] [Fintype E] [Fintype U] [Fintype W]
    [Fintype D] [∀ t, Fintype (F t)] [∀ t, Fintype (V t)]
    [∀ t, Nonempty (F t)] [∀ t, Nonempty (V t)]
    (S : Sheet l J H E U D F V)
    {C : Context X} {n T : X → ℕ} {L : (x : X) → Grid (n x) H E U W}
    {t : (x : X) → Ax (n x) D}

structure Fields (C : Context X) {n : X → ℕ} (L : (x : X) → Grid (n x) H E U W)
    (z : (x : X) → Position (n x) H E) : Prop where
  a : Fast C (fun x => (L x).a (z x))
  b : Fast C (fun x => (L x).b (z x))
  leftU : Series C (N := n) (fun x => (L x).leftU (z x))
  rightU : Series C (N := n) (fun x => (L x).rightU (z x))
  targetU : Series C (N := n) (fun x => (L x).targetU (z x))
  leftW : Series C (N := n) (fun x => (L x).leftW (z x))
  rightW : Series C (N := n) (fun x => (L x).rightW (z x))
  targetW : Series C (N := n) (fun x => (L x).targetW (z x))

def Banks (C : Context X) (n : X → ℕ) (L : (x : X) → Grid (n x) H E U W) :=
  ∀ ⦃Y : Type⦄ ⦃B : Context Y⦄ ⦃π : Y → X⦄, Embeds B C π →
    ∀ z : (y : Y) → Position (n (π y)) H E,
      Series B (N := n ∘ π) (fun y => (z y).1) →
      Series B (N := n ∘ π) (fun y => (z y).2) →
      Fields B (n := n ∘ π) (fun y => L (π y)) z

theorem Banks.pull {Y : Type} {B : Context Y} {π : Y → X} (h : Banks C n L)
    (e : Embeds B C π) : Banks B (n ∘ π) (fun y => L (π y)) :=
  fun ⦃_ _ _⦄ g => h (e.chain g)

theorem banks_of_ready {P A : Type} [AddCommGroup P] [AddCommGroup A]
    {M : (x : X) → PackedGrid (n x) l P A E U W} (h : Ready C n M) : Banks C n M := by
  intro Y B π e z u v
  have f := h e z ⟨u,v⟩
  exact ⟨f.left,f.right,f.frontA,f.frontB,f.frontD,f.tailA,f.tailB,f.tailD⟩

theorem all_read {A : Type} {v : (x : X) → Fin (n x) → A} (w : Width C n)
    (h : Series C v) (p : A → Prop) [DecidablePred p] :
    Tests C (fun x => ∀ i, p (v x i)) := by
  have tr : Series C (N := n) (fun _ _ => true) :=
    ⟨fun _ _ _ => Static.const _ true⟩
  refine Tests.change (same_series w (h.map (fun a => decide (p a))) tr) ?_
  intro x
  simp only [funext_iff,decide_eq_true_eq]

def glue (a : Σ t, F t) (v : Σ t, V t) : PairLetter F V :=
  ⟨a.1,a.2,if h : v.1 = a.1 then h ▸ v.2 else Classical.arbitrary _⟩

theorem word_read {a : (x : X) → Family F (t x)} {v : (x : X) → Family V (t x)}
    (u : Series C (N := n) (fun x => pair F (t x) (a x)))
    (b : Series C (N := n) (fun x => pair V (t x) (v x))) :
    Series C (N := n) (fun x => word (t x) (a x) (v x)) := by
  apply (u.zip b glue).change
  intro x
  funext i
  simp [word,glue,pair]

theorem coefficient_read (w : Width C n) (h : Series C t) (p : NatFast C T) :
    Fast C (fun x => S.coeff (T x) (t x)) :=
  Displacement.compute (v := fun x => S.grades (t x)) w (h.map S.level) p

theorem old_fields (w : Banks C n L) {v : (x : X) → Family V (t x)}
    (a : Series C (N := n) (fun x => pair V (t x) (v x))) :
    Fields C (n := n) L (fun x => (S.old (t x) (v x)).1) :=
  w C.self _ (a.map (fun r => (S.receiver r).1.1)) (a.map (fun r => (S.receiver r).1.2))

theorem eligible_read (w : Width C n) (r : Banks C n L) {v : (x : X) → Family V (t x)}
    (a : Series C (N := n) (fun x => pair V (t x) (v x))) :
    Tests C (fun x => S.eligible (L x) (t x) (v x)) := by
  refine Tests.change ((all_read w a (fun z => S.keep z = true)).and
    (same_series w (a.map (fun z => (S.receiver z).2)) (S.old_fields r a).targetU)) (fun _ => Iff.rfl)

theorem useful_read (w : Width C n) (r : Banks C n L)
    {z : (x : X) → Ax (n x) (PairLetter F V)} (a : Series C z) :
    Tests C (fun x => S.useful (L x) (z x)) := by
  have srcs := a.map S.src
  have p := r C.self (fun x => (row (S.source (z x))).1)
    (srcs.map (fun z => z.1.1.1)) (srcs.map (fun z => z.1.1.2))
  refine Tests.change ((all_read w a S.accept).and (((same_series w srcs (a.map S.dst)).not).and
    (same_series w (srcs.map (fun z => z.1.2)) p.targetU))) (fun _ => Iff.rfl)

end Close.Join.Sheet
