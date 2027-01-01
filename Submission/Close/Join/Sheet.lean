import Submission.Close.Join.Probe
import Submission.Close.Join.Multiplicity
import Submission.BOne.SumDeposits

/-! A local sheet specifies which data are known on each side of the
join. The left alphabet F stores missing digits. V is the visible
alphabet. Both may vary with the current displacement and old tag. -/
noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 8192
set_option maxRecDepth 4096
set_option maxHeartbeats 1200000
open scoped Classical
namespace Close.Join
open Close.Color Face.Rows.Table BOne.Mixed

abbrev PairLetter {D : Type} (F V : D → Type) := Σ t, F t × V t
abbrev Pattern (l J : ℕ) := Fin l → Fin (J+1)

structure Sheet (l J : ℕ) (H E U D : Type) (F V : D → Type) where
  level : D → Pattern l J
  partialRow : (Σ t, F t) → Row H E U
  otherRow : (Σ t, V t) → Row H E U
  receiver : (Σ t, V t) → Row H E U
  supplier : (Σ t, V t) → H
  recover : (Σ t, F t) → (Σ t, V t) → H
  keep : (Σ t, V t) → Bool
  verify : (Σ t, F t) → (Σ t, V t) → Bool

section
variable {D : Type} {F V : D → Type}

def missing (z : PairLetter F V) : Σ t, F t := ⟨z.1,z.2.1⟩
def visible (z : PairLetter F V) : Σ t, V t := ⟨z.1,z.2.2⟩
end

namespace Sheet
variable {H E U D : Type} {F V : D → Type} {l J d : ℕ}
    [AddCommGroup H] [AddCommGroup E] [AddCommGroup U]
    (S : Sheet l J H E U D F V)

def src (z : PairLetter F V) : Key H E U :=
  (S.receiver (visible z), S.recover (missing z) (visible z))

def dst (z : PairLetter F V) : Key H E U :=
  (S.partialRow (missing z) + S.otherRow (visible z), S.supplier (visible z))

def accept (z : PairLetter F V) :=
  S.keep (visible z) = true ∧ S.verify (missing z) (visible z) = true

/-- A finite test for the local codec, with no asymptotic or algorithmic
assumption. The test includes the diagonal, which is removed after
assembling the full words, never on a per-letter basis. -/
structure Exact (rel : Key H E U → Key H E U → Prop)
    (shape : Key H E U → Key H E U → Pattern l J) : Prop where
  sound : ∀ z, S.accept z → rel (S.src z) (S.dst z) ∧
    S.level z.1 = shape (S.src z) (S.dst z)
  complete : ∀ x y, rel x y → ∃ z, S.accept z ∧ S.src z = x ∧ S.dst z = y
  unique : ∀ z w, S.accept z → S.accept w → S.src z = S.src w → S.dst z = S.dst w → z = w

def word (t : Ax d D) (a : Family F t) (v : Family V t) : Ax d (PairLetter F V) :=
  fun i => ⟨t i,a i,v i⟩

def source (z : Ax d (PairLetter F V)) : Ax d (Key H E U) := S.src ∘ z
def target (z : Ax d (PairLetter F V)) : Ax d (Key H E U) := S.dst ∘ z
def admitted (z : Ax d (PairLetter F V)) := ∀ i, S.accept (z i)

def grades (t : Ax d D) (i : Balance.Cells d l) := S.level (t i.1) i.2
def coeff (T : ℕ) (t : Ax d D) := Face.Kernel.K J T (fun i => (S.grades t i).val)

def combine (n : ℕ) (F V : D → Type) :
    (Σ t : Ax n D, Family F t × Family V t) ≃ Ax n (PairLetter F V) where
  toFun z := word z.1 z.2.1 z.2.2
  invFun v := ⟨fun i => (v i).1, fun i => (v i).2.1, fun i => (v i).2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

variable {S} {rel : Key H E U → Key H E U → Prop}
    {shape : Key H E U → Key H E U → Pattern l J}

def linked (rel : Key H E U → Key H E U → Prop) (x y : Ax d (Key H E U)) :=
  ∀ i, rel (x i) (y i)

def score (shape : Key H E U → Key H E U → Pattern l J) (T : ℕ)
    (x y : Ax d (Key H E U)) :=
  Face.Kernel.K J T (fun i : Balance.Cells d l => (shape (x i.1) (y i.1) i.2).val)

theorem Exact.pair (e : S.Exact rel shape) (z : Ax d (PairLetter F V)) (h : S.admitted z) :
    linked rel (S.source z) (S.target z) :=
  fun i => (e.sound _ (h i)).1

theorem Exact.weight (e : S.Exact rel shape) (z : Ax d (PairLetter F V))
    (h : S.admitted z) (T : ℕ) :
    S.coeff T (fun i => (z i).1) = score shape T (S.source z) (S.target z) := by
  apply congrArg (Face.Kernel.K J T)
  funext i
  exact congrArg (fun a : Pattern l J => (a i.2).val) (e.sound _ (h i.1)).2

theorem Exact.encode (e : S.Exact rel shape) (x y : Ax d (Key H E U)) (h : linked rel x y) :
    ∃ z, S.admitted z ∧ S.source z = x ∧ S.target z = y := by
  choose z hz using fun i => e.complete _ _ (h i)
  exact ⟨z,fun i => (hz i).1,funext fun i => (hz i).2.1,funext fun i => (hz i).2.2⟩

theorem Exact.inject (e : S.Exact rel shape) (z w : Ax d (PairLetter F V))
    (hz : S.admitted z) (hw : S.admitted w)
    (hs : S.source z = S.source w) (ht : S.target z = S.target w) : z = w :=
  funext fun i => e.unique _ _ (hz i) (hw i) (congrFun hs i) (congrFun ht i)

end Sheet
end Close.Join
