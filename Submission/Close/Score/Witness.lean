import Submission.Close.Score.Axes

/-! A passing triple is forced by the physical word and the low index.
This is the equality between trilinear multiplicities and hit counts. -/
noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 8192
set_option maxRecDepth 4096
set_option maxHeartbeats 1200000
open scoped Classical
namespace Close.Score
open Close.Color Close.Join Close.Join.Sheet Face.Rows Face.Rows.Table BOne.Mixed Finset

variable {H E U W D : Type} {F V : D → Type} {l J d : ℕ}
    [AddCommGroup H] [AddCommGroup E] [AddCommGroup U] [AddCommGroup W]
    (S : Sheet l J H E U D F V) (L : Grid d H E U W)
variable {Z : Type} (P : Rule Z U W) (m : Ax d Z) (T : ℕ)

theorem recover (eq : Bool) (z : Ax d (PairLetter F V))
    (t : Triple d (Stamp l J Z H E U W) (Paint H E U W))
    (h : allTests (stencil S P eq) (select L P m T l J) z t) :
    triple S L m z (readLow t) = t := by
  have v := recover_stamp S L P m T (visible ∘ z) t.1 h.1 (fun i => (h.2.2.2 i).1)
  have b : point t.2.2 = rhs S z (readLow t) :=
    Prod.ext (funext fun i => (h.2.2.2 i).2.1) rfl
  have sum : point t.2.1 + point t.2.2 = (dest S z).1 :=
    Prod.ext (funext fun i => congrArg Prod.fst (h.2.2.2 i).2.2.1)
      (funext fun i => congrArg Prod.snd (h.2.2.2 i).2.2.1)
  rw [b] at sum
  have a : point t.2.1 = lhs S z (readLow t) := eq_sub_iff_add_eq.mpr sum
  exact Prod.ext v.symm (Prod.ext ((congrArg (left L) a).symm.trans h.2.1.symm)
    ((congrArg (right L) b).symm.trans h.2.2.1.symm))

theorem passes (eq : Bool) (z : Ax d (PairLetter F V)) (j : Ax d E) :
    allTests (stencil S P eq) (select L P m T l J) z (triple S L m z j) ↔
      active T (pattern S (fun i => (z i).1)) ∧ accepted S L P m eq z j := by
  constructor
  · intro h
    have r := (test_stamp S L P m T (visible ∘ z)).mp ⟨h.1,fun i => (h.2.2.2 i).1⟩
    refine ⟨r.1,r.2,?_,fun i => (h.2.2.2 i).2.2.2.2.1,fun i => (h.2.2.2 i).2.2.2.2.2⟩
    intro he
    exact Prod.ext (funext fun i => congrArg Prod.fst ((h.2.2.2 i).2.2.2.1 he))
      (funext fun i => congrArg Prod.snd ((h.2.2.2 i).2.2.2.1 he))
  · rintro ⟨a,b,c,f,w⟩
    have r := (test_stamp S L P m T (visible ∘ z)).mpr ⟨a,b⟩
    refine ⟨r.1,rfl,rfl,fun i => ⟨r.2 i,rfl,?_,?_,f i,w i⟩⟩
    · have add : lhs S z j + rhs S z j = (dest S z).1 := sub_add_cancel _ _
      exact Prod.ext (congrFun (congrArg Prod.fst add) i) (congrFun (congrArg Prod.snd add) i)
    · intro he
      exact Prod.ext (congrFun (congrArg Prod.fst (c he)) i) (congrFun (congrArg Prod.snd (c he)) i)

variable [Fintype H] [Fintype E] [Fintype U] [Fintype W] [Fintype Z]

theorem hit_census (eq : Bool) (z : Ax d (PairLetter F V)) :
    census (stencil S P eq) (select L P m T l J) z =
      ∑ j, flag (active T (pattern S (fun i => (z i).1)) ∧ accepted S L P m eq z j) :=
  tally _ _ (triple S L m z) readLow
    (recover S L P m T eq z) (fun _ => rfl) (passes S L P m T eq z)

variable [∀ t, Fintype (F t)] [∀ t, Fintype (V t)]
    [∀ t, Nonempty (F t)] [∀ t, Nonempty (V t)]
variable [Fintype D]

def Xvalue (eq : Bool) := evaluate (stencil S P eq) (select L P m T l J)

theorem X_exact (eq : Bool) : Xvalue S L P m T eq = X S L P m T eq := by
  rw [Xvalue,exchange]
  apply congrArg Nat.cast
  rw [← (combine d F V).sum_comp (census (stencil S P eq) (select L P m T l J)),
    Fintype.sum_sigma,X,batches,sum_filter]
  refine sum_congr rfl fun t _ => ?_
  rw [Fintype.sum_prod_type]
  have a (b : Family F t × Family V t) :
      census (stencil S P eq) (select L P m T l J) (combine d F V (⟨t,b⟩)) =
      ∑ j, flag (active T (pattern S t) ∧ accepted S L P m eq (word t b.1 b.2) j) :=
    hit_census S L P m T eq (word t b.1 b.2)
  by_cases h : active T (pattern S t) <;> simp only [a,h,if_true,if_false,true_and,false_and,
    hitCount] <;> simp [flag]

end Close.Score
