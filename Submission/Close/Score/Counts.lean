import Submission.Close.Physical.Program

/-! The prefix relation is local; the colors being compared can depend
on every digit of the position. Setting both tests to equality gives
the exact join counts before canonical-representation checks. -/
noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 8192
set_option maxRecDepth 4096
set_option maxHeartbeats 1200000
open scoped Classical
namespace Close.Score
open Close.Color Close.Join Close.Join.Sheet Face.Rows Face.Rows.Table BOne.Mixed Finset

def flag (p : Prop) := if p then (1 : ℕ) else 0

theorem flag_congr {p q : Prop} (h : p ↔ q) : flag p = flag q := congrArg flag (propext h)

structure Rule (Z U W : Type) where
  front : Z → U → U → Prop
  tail : Z → W → W → Prop

def exactRule (U W : Type) : Rule Unit U W := ⟨fun _ => Eq,fun _ => Eq⟩
def endMode (d : ℕ) : Ax d Unit := fun _ => ()

variable {H E U W D : Type} {F V : D → Type} {l J d : ℕ}
    [AddCommGroup H] [AddCommGroup E] [AddCommGroup U] [AddCommGroup W]
    [Fintype H] [Fintype E] [Fintype U] [Fintype W]
    (S : Sheet l J H E U D F V) (L : Grid d H E U W)
variable {Z : Type} (P : Rule Z U W) (m : Ax d Z)

def receiver (z : Ax d (Σ t, V t)) := rowOf S.receiver z

def observed (z : Ax d (Σ t, V t)) :=
  (∀ i, S.keep (z i) = true) ∧
    ∀ i, P.front (m i) ((receiver S z).2 i) (L.targetU (receiver S z).1 i)

def old (z : Ax d (PairLetter F V)) := (row (S.source z)).1
def dest (z : Ax d (PairLetter F V)) := row (S.target z)
def rhs (z : Ax d (PairLetter F V)) (j : Ax d E) : Position d H E := (col (S.target z),j)
def lhs (z : Ax d (PairLetter F V)) (j : Ax d E) := (dest S z).1 - rhs S z j

def compatible (eq : Bool) (z : Ax d (PairLetter F V)) (j : Ax d E) :=
  (eq = true → old S z = (dest S z).1) ∧
    (∀ i, P.front (m i) ((dest S z).2 i)
      (L.leftU (lhs S z j) i + L.rightU (rhs S z j) i)) ∧
    ∀ i, P.tail (m i) (L.targetW (old S z) i)
      (L.leftW (lhs S z j) i + L.rightW (rhs S z j) i)

def accepted (eq : Bool) (z : Ax d (PairLetter F V)) (j : Ax d E) :=
  observed S L P m (visible ∘ z) ∧ compatible S L P m eq z j

theorem observed_final (t : Ax d D) (v : Family V t) :
    observed S L (exactRule U W) (endMode d) (pair V t v) ↔ S.eligible L t v :=
  and_congr_right fun _ => funext_iff.symm

theorem compatible_final (z : Ax d (PairLetter F V)) (j : Ax d E) :
    compatible S L (exactRule U W) (endMode d) false z j ↔
      L.pass (old S z) (lhs S z j) (rhs S z j) (dest S z).2 := by
  simp only [compatible,exactRule,Bool.false_eq_true,false_implies,true_and,Table.pass,Pi.add_def]
  exact and_congr (funext_iff.symm.trans eq_comm) (funext_iff.symm.trans eq_comm)

variable [∀ t, Fintype (F t)] [∀ t, Fintype (V t)]
    [∀ t, Nonempty (F t)] [∀ t, Nonempty (V t)]
variable [Fintype D]

def views (t : Ax d D) :=
  ∑ v : Family V t, flag (observed S L P m (pair V t v))

def hitCount (eq : Bool) (t : Ax d D) :=
  ∑ a : Family F t, ∑ v : Family V t, ∑ j : Ax d E,
    flag (accepted S L P m eq (word t a v) j)

def pattern (t : Ax d D) : Ax d (Pattern l J) := S.level ∘ t

def active (T : ℕ) (p : Ax d (Pattern l J)) :=
  Face.Kernel.K J T (fun i : Balance.Cells d l => (p i.1 i.2).val) ≠ 0 ∧
    ¬ ∀ i j, (p i j).val = 0

def batches (T d : ℕ) := (univ : Finset (Ax d D)).filter (fun t => active T (pattern S t))

def Y (T : ℕ) := ∑ t ∈ batches S T d, views S L P m t
def X (T : ℕ) (eq : Bool) := ∑ t ∈ batches S T d, hitCount S L P m eq t

end Close.Score
