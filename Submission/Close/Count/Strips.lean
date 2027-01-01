import Submission.Close.Count.Local
import Submission.Close.Physical.Frame

/-! Reduce costs on packed axes to single-letter sums, including
the same-position condition. This step does not use the coverage or
canonical-representation tests to lower the measured work. -/
noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 8192
set_option maxRecDepth 4096
set_option maxHeartbeats 1200000
open scoped Classical
namespace Close.Count
open Close.Color Close.Join Close.Join.Sheet Close.Choose Close.Score
open Finset BOne.Mixed
open Close.Physical
variable {P A E U D : Type} {F V : D → Type} {J l : ℕ}
    [AddCommGroup P] [AddCommGroup A] [AddCommGroup E] [AddCommGroup U]
    [Fintype D] [∀ t, Fintype (F t)] [∀ t, Fintype (V t)]
    (B : Close.Physical.Frame J P A E U D F V)

def viewWeight (t : D) := ∑ v : V t, Score.flag (B.keep t v = true)

def localTest (same : Bool) (t : D) (a : F t) (v : V t) :=
  B.keep t v = true ∧ (same = true →
    (B.src ⟨t,a,v⟩).1.1 = (B.dst ⟨t,a,v⟩).1.1)

def hitWeight (same : Bool) (t : D) :=
  ∑ a : F t, ∑ v : V t, Score.flag (localTest B same t a v)

theorem strip_visible (t : Ax l D) :
    visits (B.sheet l) t = ∏ i, viewWeight B (t i) := by
  unfold visits viewWeight
  rw [← options (I := fun i => V (t i)) (fun i v => B.keep (t i) v = true)]
  apply sum_congr rfl
  intro v _
  exact flag_congr (by simp only [Close.Physical.Frame.sheet,decide_eq_true_eq])

theorem strip_equal (z : Close.Physical.Frame.Pack l F V) :
    ((B.sheet l).src z).1.1 = ((B.sheet l).dst z).1.1 ↔
    ∀ i, (B.src (Close.Physical.Frame.unpack z i)).1.1 = (B.dst (Close.Physical.Frame.unpack z i)).1.1 := by
  have eq (x y : Bundle l P A E U) : x.1.1 = y.1.1 ↔
      ∀ i, (Marking.split x i).1.1 = (Marking.split y i).1.1 := by
    simp only [Marking.split,Address.digit,Prod.ext_iff,funext_iff,forall_and]
  rw [eq,B.src_eq,B.dst_eq] <;> rfl

theorem strip_hit (same : Bool) (t : Ax l D) :
    hits (B.sheet l) same t = ∏ i, hitWeight B same (t i) := by
  unfold hits hitWeight
  rw [← choices (I := fun i => F (t i)) (K := fun i => V (t i)) (fun i => localTest B same (t i))]
  refine sum_congr rfl fun a _ => sum_congr rfl fun v _ => flag_congr ?_
  unfold test
  rw [strip_equal B]
  cases same <;> simp only [Close.Physical.Frame.sheet,Close.Physical.Frame.unpack,localTest,decide_eq_true_eq,forall_and,
    true_implies,Bool.false_eq_true,false_implies,and_true]

theorem strip_size (t : Ax l D) :
    missingCount (fun t : Ax l D => Close.Physical.Frame.Axis F t) t =
      ∏ i, Fintype.card (F (t i)) := by
  unfold missingCount Close.Physical.Frame.Axis Family
  rw [Fintype.card_pi]

def sumWeight (w : D → ℕ) (y : ℕ) :=
  ∑ t, w t * y^(Face.Kernel.credit J (B.stage t).val)

theorem mass_power (y : ℕ) (w : D → ℕ) (u : Ax l D → ℕ)
    (factor : ∀ t, u t = ∏ i, w (t i)) :
    mass (B.sheet l) u y = (sumWeight B w y)^l := by
  let f := fun t => w t * y^(Face.Kernel.credit J (B.stage t).val)
  have e := Fintype.prod_sum (κ := fun _ : Fin l => D) (fun _ : Fin l => f)
  rw [prod_const,card_univ,Fintype.card_fin] at e
  change (∑ t : Ax l D, u t * y^(credits (B.sheet l) t)) = (∑ t, f t)^l
  rw [e]
  refine sum_congr rfl fun t _ => ?_
  rw [factor]
  unfold f
  rw [prod_mul_distrib,Finset.prod_pow_eq_pow_sum] <;> rfl

theorem left_mass (y l : ℕ) :
    mass (B.sheet l) (missingCount (fun t : Ax l D => Close.Physical.Frame.Axis F t)) y =
      (sumWeight B (missingCount F) y)^l :=
  mass_power B y (missingCount F) _ strip_size

theorem right_mass (y l : ℕ) :
    mass (B.sheet l) (missingCount (fun t : Ax l D => Close.Physical.Frame.Axis V t)) y =
      (sumWeight B (missingCount V) y)^l :=
  mass_power B y (missingCount V) _ strip_size

theorem pass_mass (y l : ℕ) :
    mass (B.sheet l) (visits (B.sheet l)) y = (sumWeight B (viewWeight B) y)^l :=
  mass_power B y _ _ (strip_visible B)

theorem count_mass (same : Bool) (y l : ℕ) :
    mass (B.sheet l) (hits (B.sheet l) same) y = (sumWeight B (hitWeight B same) y)^l :=
  mass_power B y _ _ (strip_hit B same)

end Close.Count
