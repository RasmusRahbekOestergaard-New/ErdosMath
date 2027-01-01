import Submission.Close.Score.Witness

/-! For views the hidden letter is absent. Both supplier alphabets
are Unit, so this contraction is just the sum of a product of small
counts against the receiver predicate. -/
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

def viewMask (v : Σ t, V t) (_a : Unit) (q : Stamp l J Z H E U W) (_b : Unit) :=
  localView S v q

def viewSelect (l J : ℕ) : Select d (Stamp l J Z H E U W) Unit where
  out := demanded L P m T
  left _ := True
  right _ := True

def single (v : Ax d (Σ t, V t)) (_ : Unit) : Triple d (Stamp l J Z H E U W) Unit :=
  (stamp S L m v,fun _ => (),fun _ => ())

def viewsEquiv (d : ℕ) (V : D → Type) :
    (Σ t : Ax d D, Family V t) ≃ Ax d (Σ i, V i) where
  toFun x := pair V x.1 x.2
  invFun z := ⟨fun i => (z i).1,fun i => (z i).2⟩
  left_inv _ := rfl
  right_inv _ := rfl

variable [Fintype H] [Fintype E] [Fintype U] [Fintype W] [Fintype Z]

theorem view_census (v : Ax d (Σ t, V t)) :
    census (viewMask S) (viewSelect L P m T l J) v =
      flag (active T (pattern S (fun i => (v i).1)) ∧ observed S L P m v) := by
  let good := fun _ : Unit => active T (pattern S (fun i => (v i).1)) ∧ observed S L P m v
  have h : census (viewMask S) (viewSelect L P m T l J) v = ∑ i, flag (good i) := by
    refine tally _ good (single S L m v) (fun _ => ()) ?_ (fun _ => rfl) ?_
    · intro a ha
      exact Prod.ext (recover_stamp S L P m T v a.1 ha.1 ha.2.2.2).symm (Subsingleton.elim _ _)
    · intro _
      constructor
      · exact fun a => (test_stamp S L P m T v).mp ⟨a.1,a.2.2.2⟩
      · intro a
        have r := (test_stamp S L P m T v).mpr a
        exact ⟨r.1,trivial,trivial,r.2⟩
  simpa only [Fintype.sum_unique,good] using h

variable [Fintype D] [∀ i, Fintype (V i)]

def Yvalue := evaluate (viewMask S) (viewSelect L P m T l J)

theorem Y_exact : Yvalue S L P m T = Y S L P m T := by
  rw [Yvalue,exchange]
  apply congrArg Nat.cast
  rw [← (viewsEquiv d V).sum_comp (census (viewMask S) (viewSelect L P m T l J)),
    Fintype.sum_sigma,Y,batches,sum_filter]
  refine sum_congr rfl fun t _ => ?_
  have a (v : Family V t) :
      census (viewMask S) (viewSelect L P m T l J) (viewsEquiv d V ⟨t,v⟩) =
      flag (active T (pattern S t) ∧ observed S L P m (pair V t v)) :=
    view_census S L P m T (pair V t v)
  by_cases h : active T (pattern S t) <;>
    simp only [a,h,if_true,if_false,true_and,false_and,views] <;> simp [flag]

end Close.Score
