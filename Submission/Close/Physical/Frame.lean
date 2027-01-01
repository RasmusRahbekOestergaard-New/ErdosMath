import Submission.Close.Join.Direct

/-! One physical block. All functions act on finite alphabets. The
intersection is a subset of old source bits. Only this subset travels
with a left record. The visible complement stays on the right. -/
noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 8192
set_option maxRecDepth 4096
set_option maxHeartbeats 1200000
open scoped Classical
namespace Close.Physical
open Close.Color Close.Join Close.Join.Sheet Face.Rows.Table Finset

abbrev R (P A E U : Type) := Row (P × A) E U

structure Frame (J : ℕ) (P A E U D : Type) (F V : D → Type) where
  stage : D → Fin (J+1)
  part : ∀ t, F t → R P A E U
  rest : ∀ t, V t → R P A E U
  oldRow : ∀ t, V t → R P A E U
  newHigh : ∀ t, V t → P × A
  oldHigh : ∀ t, F t → V t → P × A
  keep : ∀ t, V t → Bool
  check : ∀ t, F t → V t → Bool

namespace Frame

variable {P A E U D G O : Type} {F V : D → Type} {J l : ℕ}
    [AddCommGroup P] [AddCommGroup A] [AddCommGroup E] [AddCommGroup U] [AddCommGroup G]
    (B : Frame J P A E U D F V) (M : Marking P A E U G O)

def src (z : PairLetter F V) : Atom P A E U :=
  (B.oldRow z.1 z.2.2,B.oldHigh z.1 z.2.1 z.2.2)

def dst (z : PairLetter F V) : Atom P A E U :=
  (B.part z.1 z.2.1 + B.rest z.1 z.2.2,B.newHigh z.1 z.2.2)

def eligible (z : PairLetter F V) :=
  B.keep z.1 z.2.2 = true ∧ B.check z.1 z.2.1 z.2.2 = true

def grade (J : ℕ) (M : Marking P A E U G O) (x y : Atom P A E U) : Fin (J+1) :=
  ⟨level M.gen J (M.label y - M.label x),Nat.lt_succ_of_le (level_le M.gen J _)⟩

structure Exact : Prop where
  sound : ∀ z, B.eligible z → M.layout.same (B.src z) (B.dst z) ∧
    B.stage z.1 = grade J M (B.src z) (B.dst z)
  complete : ∀ x y, M.layout.same x y → ∃ z, B.eligible z ∧ B.src z = x ∧ B.dst z = y
  unique : ∀ z w, B.eligible z → B.eligible w → B.src z = B.src w → B.dst z = B.dst w → z = w

abbrev Axis (F : D → Type) (t : Ax l D) := BOne.Mixed.Family F t

def stripe (y : Ax l (P × A)) : High l P A := (fun i => (y i).1,fun i => (y i).2)

def stack (r : Ax l (R P A E U)) : Row (High l P A) (Ax l E) (Ax l U) :=
  ((stripe (fun i => (r i).1.1),fun i => (r i).1.2),fun i => (r i).2)

def line {C : Type} (c : C) (f : ∀ t, F t → V t → C)
    (a : Σ t : Ax l D, Axis F t) (v : Σ t : Ax l D, Axis V t) (i : Fin l) : C :=
  if e : a.1 i = v.1 i then f (v.1 i) (cast (congrArg F e) (a.2 i)) (v.2 i)
  else c

@[simp] theorem line_apply {C : Type} (c : C) (f : ∀ t, F t → V t → C)
    (t : Ax l D) (a : Axis F t) (v : Axis V t) (i : Fin l) :
    line c f ⟨t,a⟩ ⟨t,v⟩ i = f (t i) (a i) (v i) := by simp [line]

def sheet (l : ℕ) :
    Sheet l J (High l P A) (Ax l E) (Ax l U) (Ax l D)
      (fun t => Axis F t) (fun t => Axis V t) where
  level t i := B.stage (t i)
  partialRow a := stack (fun i => B.part (a.1 i) (a.2 i))
  otherRow v := stack (fun i => B.rest (v.1 i) (v.2 i))
  receiver v := stack (fun i => B.oldRow (v.1 i) (v.2 i))
  supplier v := stripe (fun i => B.newHigh (v.1 i) (v.2 i))
  recover a v := stripe (line 0 B.oldHigh a v)
  keep v := decide (∀ i, B.keep (v.1 i) (v.2 i) = true)
  verify a v := decide (∀ i, line false B.check a v i = true)

abbrev Pack (l : ℕ) (F V : D → Type) :=
  PairLetter (D := Ax l D) (fun t => Axis F t) (fun t => Axis V t)

def unpack (z : Pack l F V) : Ax l (PairLetter F V) :=
  fun i => ⟨z.1 i,z.2.1 i,z.2.2 i⟩

def pack (v : Ax l (PairLetter F V)) : Pack l F V :=
  ⟨fun i => (v i).1,fun i => (v i).2.1,fun i => (v i).2.2⟩

theorem src_eq (z : Pack l F V) :
    Marking.split ((B.sheet l).src z) = B.src ∘ unpack z := by
  rcases z with ⟨t,a,v⟩
  funext i
  simp only [Sheet.src,Marking.split,Address.digit,sheet,visible,missing,
    stack,stripe,line_apply,Function.comp_apply,src,unpack]

theorem dst_eq (z : Pack l F V) :
    Marking.split ((B.sheet l).dst z) = B.dst ∘ unpack z := rfl

theorem accepted (z : Pack l F V) : (B.sheet l).accept z ↔ ∀ i, B.eligible (unpack z i) := by
  rcases z with ⟨t,a,v⟩
  simp only [Sheet.accept,sheet,visible,missing,line_apply,decide_eq_true_eq,eligible,unpack,forall_and]

end Frame
end Close.Physical
