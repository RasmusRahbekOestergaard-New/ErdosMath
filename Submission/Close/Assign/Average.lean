import Submission.Close.Assign.Estimate

/-! The tag averaging pays the deficit of individual row pools.
All tags together cover a constant fraction of the row space. -/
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
variable [Fintype T] [Nonempty T] (s : T → Finset V)

def rows (f : T → V → Y) :=
  avg univ fun t => avg univ fun u => cross (s t) (s u) (f t) (f u)

def columns (f : T → V → Y) :=
  avg univ fun t => localCost (s t) (f t)

theorem rows_nn (f : T → V → Y) : 0 ≤ rows s f :=
  nn fun _ _ => nn fun _ _ => cross_nn _ _ _ _

theorem columns_nn (f : T → V → Y) : 0 ≤ columns s f :=
  nn fun _ _ => cross_nn _ _ _ _

theorem level (t : T) :
    avg univ (fun u => 1 + (num T + 2) * ind (u = t)) ≤ 4 := by
  have h : 1 ≤ num T := by
    unfold num
    exact_mod_cast (show 1 ≤ Fintype.card T from Fintype.card_pos)
  rw [add,const univ_nonempty,left,atom]
  have a : (num T + 2) * (1 / num T) ≤ 3 := by
    rw [← mul_div_assoc,mul_one,div_le_iff₀ (num_pos T)]
    linarith only [h]
  linarith only [a]

theorem global_mean (f : D → T → V → Y)
    (ne : ∀ t, (s t).Nonempty)
    (same : ∀ t, avg univ (fun q => localCost (s t) (f q t)) ≤ num T + 2)
    (diff : ∀ t u, t ≠ u → ∀ x y,
      pairCost (fun q => f q t x) (fun q => f q u y) = 1/num Y) :
    avg univ (fun q => rows s (f q)) ≤ 4 := by
  unfold rows
  rw [swap]
  apply bound univ_nonempty
  intro t _
  rw [swap]
  apply le_trans _ (level t)
  refine mono fun u _ => ?_
  by_cases h : t = u
  · subst u
    simp only [ind,if_true,mul_one]
    exact (same t).trans (le_add_of_nonneg_left zero_le_one)
  · rw [across (ne t) (ne u) (fun q => f q t) (fun q => f q u) (diff t u h)]
    exact le_add_of_nonneg_right (mul_nonneg
      (add_nonneg (num_pos _).le (by norm_num)) (nonneg _))

theorem column_mean (f : D → T → V → Y)
    (same : ∀ t, avg univ (fun q => localCost (s t) (f q t)) ≤ 3) :
    avg univ (fun q => columns s (f q)) ≤ 3 := by
  unfold columns
  rw [swap]
  exact bound univ_nonempty fun t _ => same t

end Estimate
end Close.Assign
