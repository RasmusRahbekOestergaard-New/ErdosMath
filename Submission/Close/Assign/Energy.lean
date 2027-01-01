import Submission.Close.Assign.Average

/-! Image size via a weighted second moment. The two stages of
sampling need not have pools of the same size. -/
noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 8192
set_option maxRecDepth 4096
set_option maxHeartbeats 1200000
open scoped Classical
namespace Close.Assign
open Finset Close.Physical Close.Physical.Nine Close.Histogram Close.Draw

namespace Estimate
variable {D V Y P Z T : Type} [Fintype D] [Nonempty D] [Fintype Y] [Nonempty Y]
    [Fintype P] [Fintype Z] [Nonempty P] [Nonempty Z]

def dot (a b : Y → ℝ) := num Y * ∑ y, a y * b y
def dist (s : Finset V) (f : V → Y) (y : Y) := avg s fun x => ind (f x = y)

theorem expand {W : Type} (s : Finset V) (t : Finset W)
    (f : V → Y → ℝ) (g : W → Y → ℝ) :
    avg s (fun i => avg t (fun j => dot (f i) (g j))) =
      dot (fun y => avg s (fun i => f i y)) (fun y => avg t (fun j => g j y)) := by
  unfold dot
  simp only [left,exchange,right]

theorem elementary (x z : Y) :
    dot (fun y => ind (x=y)) (fun y => ind (z=y)) = hit x z := by
  unfold dot hit
  rw [Fintype.sum_eq_single x]
  · simp [ind,eq_comm]
  · intro y h
    simp [ind,h.symm]

theorem distribution (s t : Finset V) (f g : V → Y) :
    cross s t f g = dot (dist s f) (dist t g) := by
  unfold cross dist
  simp_rw [← elementary]
  exact expand s t (fun i y => ind (f i = y)) (fun j y => ind (g j = y))

variable [Fintype T] [Nonempty T]

def mix (s : T → Finset V) (f : T → V → Y) (y : Y) :=
  avg univ (fun t => dist (s t) (f t) y)

theorem distribution_rows (s : T → Finset V) (f : T → V → Y) :
    rows s f = dot (mix s f) (mix s f) := by
  unfold rows
  simp_rw [distribution]
  exact expand univ univ (fun t => dist (s t) (f t)) (fun t => dist (s t) (f t))

theorem cauchy (p : Y → ℝ) (A : Finset Y) :
    num Y * (∑ y ∈ A, p y)^2 ≤ (A.card : ℝ) * dot p p := by
  have h := sum_mul_sq_le_sq_mul_sq A (fun _ => (1 : ℝ)) p
  simp only [one_mul,one_pow,sum_const,nsmul_eq_mul,mul_one] at h
  have e : ∑ y ∈ A, p y ^ 2 ≤ ∑ y, p y * p y := by
    simp_rw [← sq]
    exact sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => sq_nonneg _)
  apply (mul_le_mul_of_nonneg_left
    (h.trans (mul_le_mul_of_nonneg_left e (Nat.cast_nonneg _))) (num_pos Y).le).trans_eq
  unfold dot
  ring

theorem dist_nn (s : Finset V) (f : V → Y) (y : Y) : 0 ≤ dist s f y :=
  nn fun _ _ => nonneg _

theorem inside {s : Finset V} {f : V → Y} {A : Finset Y}
    (ne : s.Nonempty) (sub : ∀ x ∈ s, f x ∈ A) :
    ∑ y ∈ A, dist s f y = 1 := by
  unfold dist
  rw [← exchange]
  have h : avg s (fun x => ∑ y ∈ A, ind (f x = y)) = avg s (fun _ => 1) := by
    refine agree fun x hx => ?_
    simp [ind,sub x hx]
  exact h.trans (const ne _)

theorem local_size {s : Finset V} (ne : s.Nonempty) (f : V → Y)
    (low : localCost s f ≤ 16) :
    Fintype.card Y ≤ (s.image f).card * 16 := by
  have h := cauchy (dist s f) (s.image f)
  rw [inside ne (fun _ hx => mem_image_of_mem f hx),one_pow,mul_one,← distribution] at h
  have b := h.trans (mul_le_mul_of_nonneg_left low (Nat.cast_nonneg _))
  unfold num at b
  exact_mod_cast b

end Estimate
end Close.Assign
