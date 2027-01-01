import Submission.Close.Assign.Translate

/-! Project only the residual portion of the position. Its collision
bill is assessed on all physical words and all motions. -/
noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 8192
set_option maxRecDepth 4096
set_option maxHeartbeats 1200000
open scoped Classical
namespace Close.Assign
open Finset Close.Physical Close.Physical.Nine Close.Histogram Close.Draw

variable {T I P Z A : Type} [Fintype I] [AddCommGroup P] [AddCommGroup Z] [AddCommGroup A]
variable [Fintype T] [AddCommGroup T] [Fintype P] [Fintype Z] [Fintype A]
    {G V : Type} [Fintype G] [AddCommGroup G] [Fintype V] [AddCommGroup V]
    (L : Plan T I) (μ : Motion G T I Plane) (φ : Z →+ V)
    (q : Seed T I P Z A)

def tagRow (x : Word T I Plane) : Word T I Plane :=
  (x.1,Part.row.restrict L x.1 x.2)

def label (x : Word T I Plane) := φ (row q x.1 x.2).2

def conflict (x y : Word T I Plane) :=
  tagRow L x ≠ tagRow L y ∧ label φ q (tagRow L x) = label φ q (tagRow L y)

def incidents :=
  ∑ g, ∑ x, Score.flag (conflict L φ q x (μ.turn g x))

def loss :=
  avg univ (fun g => avg univ (fun x => num V * ind (conflict L φ q x (μ.turn g x))))

theorem loss_nn : 0 ≤ loss L μ φ q :=
  nn fun _ _ => nn fun _ _ => mul_nonneg (num_pos V).le (nonneg _)

theorem conflict_mean (sur : Function.Surjective φ) (x y : Word T I Plane) :
    avg univ (fun q : Seed T I P Z A => num V * ind (conflict L φ q x y)) ≤ 1 := by
  have u : 0 < num V := num_pos _
  rw [left]
  by_cases h : tagRow L x = tagRow L y
  · have z (a : Seed T I P Z A) : ind (conflict L φ a x y) = 0 := by
      rw [ind,if_neg (fun e => e.1 h)]
    simp_rw [z,const univ_nonempty]
    simp
  · have eq := projected (t := (tagRow L x).1) (u := (tagRow L y).1)
      (x := (tagRow L x).2) (y := (tagRow L y).2) (P := P) (A := A) φ sur h
    calc
      _ ≤ num V * pairCost
          (fun a : Seed T I P Z A => label φ a (tagRow L x))
          (fun a => label φ a (tagRow L y)) :=
        mul_le_mul_of_nonneg_left (mono fun _ _ => imply (fun e => e.2)) u.le
      _ = num V * (1 / num V) := congrArg (num V * ·) eq
      _ = _ := mul_div_cancel₀ 1 u.ne'

theorem loss_mean (sur : Function.Surjective φ) :
    avg univ (fun q : Seed T I P Z A => loss L μ φ q) ≤ 1 := by
  unfold loss
  rw [swap]
  refine bound univ_nonempty fun g _ => ?_
  rw [swap]
  exact bound univ_nonempty fun x _ => conflict_mean L φ sur x (μ.turn g x)

theorem real_flag (p : Prop) : ind p = (Score.flag p : ℝ) := by
  by_cases h : p <;> simp [Score.flag,ind,h]

theorem incident_bound (h : loss L μ φ q ≤ 8) :
    Fintype.card V * incidents L μ φ q ≤ 8 * Fintype.card G * Fintype.card (Word T I Plane) := by
  unfold loss at h
  simp only [Draw.all,← sum_div,← mul_sum,real_flag,← Nat.cast_sum] at h
  rw [div_le_iff₀ (num_pos G),div_le_iff₀ (num_pos (Word T I Plane))] at h
  change num V * (incidents L μ φ q : ℝ) ≤ 8 * num G * num (Word T I Plane) at h
  unfold num at h
  exact_mod_cast h

end Close.Assign
