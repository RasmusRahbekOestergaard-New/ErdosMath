import Submission.Close.Score.Census

/-! One fixed output alphabet carries both the level pattern and the
local prefix length. This avoids a promise that all positions have
the same truncation. Only matching modes are included in the final
scalar product. -/
noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 8192
set_option maxRecDepth 4096
set_option maxHeartbeats 1200000
open scoped Classical
namespace Close.Score
open Close.Color Close.Join Close.Join.Sheet Face.Rows Face.Rows.Table BOne.Mixed Finset

abbrev Paint (H E U W : Type) := Row H E U × W
abbrev Stamp (l J : ℕ) (Z H E U W : Type) := (Pattern l J × Z) × Paint H E U W
abbrev Marked (d l J : ℕ) (Z H E U W : Type) := Ax d (Stamp l J Z H E U W)

variable {H E U W D : Type} {F V : D → Type} {l J d : ℕ}
    [AddCommGroup H] [AddCommGroup E] [AddCommGroup U] [AddCommGroup W]
    (S : Sheet l J H E U D F V) (L : Grid d H E U W)
variable {Z : Type} (P : Rule Z U W) (m : Ax d Z) (T : ℕ)

def point (z : Ax d (Paint H E U W)) : Position d H E :=
  (fun i => (z i).1.1.1,fun i => (z i).1.1.2)

def paint (p : Position d H E) (u : Ax d U) (w : Ax d W) : Ax d (Paint H E U W) :=
  fun i => (((p.1 i,p.2 i),u i),w i)

def left (p : Position d H E) := paint p (L.leftU p) (L.leftW p)
def right (p : Position d H E) := paint p (L.rightU p) (L.rightW p)

def levels (q : Marked d l J Z H E U W) : Ax d (Pattern l J) := fun i => (q i).1.1
def modes (q : Marked d l J Z H E U W) : Ax d Z := fun i => (q i).1.2
def colors (q : Marked d l J Z H E U W) : Ax d (Paint H E U W) := fun i => (q i).2

def demanded (q : Marked d l J Z H E U W) :=
  active T (levels q) ∧ modes q = m ∧
    (∀ i, P.front (m i) (q i).2.1.2 (L.targetU (point (colors q)) i)) ∧
    (fun i => (q i).2.2) = L.targetW (point (colors q))

def stamp (z : Ax d (Σ t, V t)) : Marked d l J Z H E U W :=
  fun i => ((S.level (z i).1,m i),(S.receiver (z i),L.targetW (receiver S z).1 i))

def localView (v : Σ t, V t) (q : Stamp l J Z H E U W) :=
  q.1.1 = S.level v.1 ∧ q.2.1 = S.receiver v ∧ S.keep v = true

theorem recover_stamp (z : Ax d (Σ t, V t)) (q : Marked d l J Z H E U W)
    (a : demanded L P m T q) (b : ∀ i, localView S (z i) (q i)) : q = stamp S L m z := by
  have position : point (colors q) = (receiver S z).1 := by
    exact Prod.ext (funext fun i => congrArg (fun x : Row H E U => x.1.1) (b i).2.1)
      (funext fun i => congrArg (fun x : Row H E U => x.1.2) (b i).2.1)
  have last := a.2.2.2
  rw [position] at last
  funext i
  exact Prod.ext (Prod.ext (b i).1 (congrFun a.2.1 i))
    (Prod.ext (b i).2.1 (congrFun last i))

theorem test_stamp (z : Ax d (Σ t, V t)) :
    (demanded L P m T (stamp S L m z) ∧
      ∀ i, localView S (z i) (stamp S L m z i)) ↔
      active T (pattern S (fun i => (z i).1)) ∧ observed S L P m z := by
  constructor
  · rintro ⟨a,b⟩
    exact ⟨a.1,fun i => (b i).2.2,a.2.2.1⟩
  · rintro ⟨live,keep,ok⟩
    exact ⟨⟨live,rfl,ok,rfl⟩,fun i => ⟨rfl,rfl,keep i⟩⟩

def triple (z : Ax d (PairLetter F V)) (j : Ax d E) :
    Triple d (Stamp l J Z H E U W) (Paint H E U W) :=
  (stamp S L m (visible ∘ z),left L (lhs S z j),right L (rhs S z j))

def readLow (t : Triple d (Stamp l J Z H E U W) (Paint H E U W)) :=
  (point t.2.2).2

def select (l J : ℕ) : Select d (Stamp l J Z H E U W) (Paint H E U W) where
  out := demanded L P m T
  left a := a = left L (point a)
  right b := b = right L (point b)

def stencil (eq : Bool) (z : PairLetter F V) (a : Paint H E U W)
    (q : Stamp l J Z H E U W) (b : Paint H E U W) :=
  localView S (visible z) q ∧
    b.1.1.1 = (S.dst z).2 ∧
    a.1.1 + b.1.1 = (S.dst z).1.1 ∧
    (eq = true → q.2.1.1 = (S.dst z).1.1) ∧
    P.front q.1.2 (S.dst z).1.2 (a.1.2 + b.1.2) ∧
    P.tail q.1.2 q.2.2 (a.2 + b.2)

end Close.Score
