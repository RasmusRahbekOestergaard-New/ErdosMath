import Submission.Close.Length.Pressure
import Submission.Close.Output.Prepare

/-! The driver takes an arbitrary embedded reader of vector-valued
keys. Its time parameter is the actual finite tensor price. It can
exceed the requested rate without affecting correctness or storage. -/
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
open Close.Physical Close.Join Close.Join.Sheet
open Close.Tensor.Transform

variable {p q d τ k r : ℕ} [Fact p.Prime]

variable {a l J g y c u v z : ℕ}

abbrev Upper (p a l : ℕ) := High l (Space.anchor p a) (Space.inner p a)
abbrev Lower (p a l : ℕ) := Ax l (Space.low p a)

def adjust {i j : ℕ} (h : i = j) : Dig p i ≃+ Dig p j := by
  subst j
  exact AddEquiv.refl _

def format (ha : 0 < a) (hl : 0 < l) :
    Format p (a*l) (Upper p a l) (Lower p a l) where
  large := Nat.mul_pos ha hl
  site := (Space.arrays p a l).pos.trans (adjust (by unfold Space.siteDim full; ring))
  hcard := by
    simp only [Upper,High,Ax,Space.anchor,Space.inner,Digits,Fintype.card_prod,
      Fintype.card_fun,Fintype.card_fin,ZMod.card,← pow_mul,← pow_add]
    congr 1
    unfold high
    ring
  ecard := by
    simp only [Lower,Ax,Space.low,Digits,Fintype.card_fun,Fintype.card_fin,ZMod.card,← pow_mul]
    congr 1
    unfold low
    ring

def colors (p a l : ℕ) [Fact p.Prime] :
    Ax l (Space.front p a) × Ax l (Space.tail p a) ≃+ Dig p (low (a*l)) :=
  (Space.combine (Space.arrays p a l).front (Space.arrays p a l).tail).trans
    (adjust (by unfold Space.fDim Space.tDim low; ring))

structure Engine (p q : ℕ) [Fact p.Prime] (H E : Type)
    [AddCommGroup H] [AddCommGroup E] [Fintype H] [Fintype E]
    extends Format p q H E where
  stride : ℕ
  pos : 0 < stride
  coefficient : ℕ
  price : ℕ
  minimum : base p q ≤ price
  program : ∀ {X : Type} {C : Context X} {m : X → ℕ}, Width C m →
    Service C (raw p q price (fun x => m x*stride)) coefficient p H E
      (fun x => m x*stride) (fun x => m x*stride*low q)

theorem pass_clock {X : Type} {C : Context X} {D : Charge X}
    {m S T M : X → ℕ} {f : (x : X) → Fin (M x) → ℤ}
    (h : Paid C S T f) (w : Width C m) (e : ∀ x, S x ≤ c*D.room x)
    (v : ℕ) (t : ∀ x, T x ≤ D.ticks x*(v*m x+241)) :
    Pay C D c f := by
  have j := h.enlarge (W := span c D.room) (L := T) e (fun _ => le_rfl)
  refine ⟨j.large,j.word,j.code.tiny ((w.left v).short.tiny.add (Tiny.const _ 241)) ?_⟩
  intro x
  exact (Nat.add_le_add_right (t x) 1).trans (by
    rw [Nat.add_mul,Nat.one_mul]
    omega)

theorem base_rate (p a l : ℕ) : base p (a*l) = Space.allowance p a l := by
  rw [base,time,Space.allowance,mul_assoc]

end Length
end Close.Outer
