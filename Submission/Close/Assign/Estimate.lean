import Submission.Close.Assign.Collision

/-! Scale the probability of a collision by the number of available
addresses. Equal words, distinct words with equal populations, and
all other pairs are charged separately. -/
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

def hit (x y : Y) := num Y * ind (x=y)
def cross (s t : Finset V) (f g : V → Y) :=
  avg s (fun x => avg t (fun y => hit (f x) (g y)))
def localCost (s : Finset V) (f : V → Y) := cross s s f f

theorem hit_nn (x y : Y) : 0 ≤ hit x y := mul_nonneg (num_pos _).le (nonneg _)

theorem cross_nn (s t : Finset V) (f g : V → Y) : 0 ≤ cross s t f g :=
  nn fun x _ => nn fun y _ => hit_nn _ _

theorem unit (f g : D → Y) (h : pairCost f g = 1/num Y) :
    avg univ (fun q => hit (f q) (g q)) = 1 := by
  unfold hit
  rw [left]
  change num Y * pairCost f g = _
  rw [h,mul_div_cancel₀ _ (num_pos _).ne']

theorem cross_mean (s t : Finset V) (f g : D → V → Y) :
    avg univ (fun q => cross s t (f q) (g q)) =
      avg s (fun x => avg t (fun y => avg univ (fun q => hit (f q x) (g q y)))) := by
  unfold cross
  rw [swap]
  exact agree fun _ _ => swap _ _ _

theorem across {s t : Finset V} (hs : s.Nonempty) (ht : t.Nonempty)
    (f g : D → V → Y)
    (h : ∀ x y, pairCost (fun q => f q x) (fun q => g q y) = 1/num Y) :
    avg univ (fun q => cross s t (f q) (g q)) = 1 := by
  rw [cross_mean]
  have e (x y) : avg univ (fun q => hit (f q x) (g q y)) = 1 := unit _ _ (h x y)
  simp_rw [e,const ht,const hs]

variable {K : Type} (π : V → K) (f : D → V → P × Z)
    (diff : ∀ x y, x ≠ y → pairCost (fun q => f q x) (fun q => f q y) ≤ 1/num Z)
    (far : ∀ x y, π x ≠ π y →
      pairCost (fun q => f q x) (fun q => f q y) = 1/num (P × Z))
include diff far

theorem charge (x y : V) :
    avg univ (fun q => hit (f q x) (f q y)) ≤
      1 + num P * ind (π y = π x) + num (P × Z) * ind (y=x) := by
  by_cases h : x = y
  · subst y
    have a := num_pos P
    simp only [hit,ind,if_true,mul_one,const univ_nonempty]
    linarith only [a]
  by_cases e : π x = π y
  · have a := mul_le_mul_of_nonneg_left (diff x y h) (num_pos (P × Z)).le
    have b : num (P × Z) * (1/num Z) = num P := by
      rw [num_mul,mul_assoc,mul_div_cancel₀ _ (num_pos _).ne',mul_one]
    rw [b] at a
    unfold hit
    rw [left]
    simp only [ind,if_pos e.symm,if_neg (Ne.symm h),mul_one,mul_zero,add_zero]
    exact a.trans (le_add_of_nonneg_left zero_le_one)
  · rw [unit _ _ (far x y e)]
    exact le_trans (le_add_of_nonneg_right (mul_nonneg (num_pos _).le (nonneg _)))
      (le_add_of_nonneg_right (mul_nonneg (num_pos _).le (nonneg _)))

theorem local_mean {s : Finset V} (hs : s.Nonempty) {m : ℕ}
    (wide : Fintype.card (P × Z) ≤ m*s.card)
    (thin : ∀ x ∈ s, (s.filter (fun y => π y = π x)).card * Fintype.card P ≤ s.card) :
    avg univ (fun q => localCost s (f q)) ≤ (m : ℝ)+2 := by
  rw [show (fun q => localCost s (f q)) = (fun q => cross s s (f q) (f q)) by rfl,
    cross_mean]
  apply bound hs
  intro x hx
  apply (mono (s := s) (fun y _ => charge π f diff far x y)).trans
  rw [add,add,const hs,left,left,point s x hx]
  have u : 0 < (s.card:ℝ) := Nat.cast_pos.mpr (card_pos.mpr hs)
  have a : num P * avg s (fun y => ind (π y = π x)) ≤ 1 := by
    rw [avg,Draw.count,← mul_div_assoc,div_le_iff₀ u,one_mul,mul_comm,num]
    exact_mod_cast thin x hx
  have b : num (P × Z) * (1 / (s.card:ℝ)) ≤ m := by
    rw [← mul_div_assoc,mul_one,div_le_iff₀ u,num]
    exact_mod_cast wide
  linarith only [a,b]

end Estimate
end Close.Assign
