import Submission.Close.Outer.StreamShades

/-! The loss is Hamming weight in the prime field. It has the same
zero set as the integer sum of squares on legal carry strings, and
does not need the choice of signed digit lifts. Every member of the
group is inspected, including padded sources whose final weight is zero. -/
noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 8192
set_option maxRecDepth 4096
set_option maxHeartbeats 1200000
open scoped Classical
namespace Close.Outer
open Word3 Word3.Ram BOne.Arrays Close.Choose
open Close.Color Word3.Rank Finset
namespace Tables
open FilterRows

variable {p d n b c : ℕ} [Fact p.Prime] {H E : Type}
    [AddCommGroup H] [AddCommGroup E] [Fintype H] [Fintype E]

namespace Ink
variable {s : ℕ} (u : Ink p d n H E) (r : Plan p n s) (j : ℕ)

def distance (z : Dig p n) : ℕ := ∑ i, if z i = 0 then 0 else 1

theorem dist_zero (z : Dig p n) : distance z = 0 ↔ z = 0 := by
  constructor
  · intro h
    funext i
    have l := single_le_sum (f := fun i => if z i = 0 then 0 else 1)
      (fun _ _ => Nat.zero_le _) (mem_univ i)
    change _ ≤ distance z at l
    rw [h] at l
    by_contra v
    change z i ≠ 0 at v
    simp [v] at l
  · rintro rfl
    simp [distance]

theorem dist_bound (z : Dig p n) : distance z ≤ n := by
  have h : distance z ≤ ∑ _i : Fin n, (1:ℕ) := by
    unfold distance
    exact sum_le_sum fun _ _ => by split <;> simp
  simpa using h

def transform {s : ℕ} (f : Dig p n →+ Dig p s) : Ink p d s H E :=
  ⟨f ∘ u.left,f ∘ u.right,f ∘ u.target,u.f,u.g⟩

theorem transformed {s : ℕ} (f : Dig p n →+ Dig p s) (q : Query d H E) (k : Ax d E) :
    (u.transform f).residual q k = f (u.residual q k) := by
  simp only [residual,transform,Function.comp_apply,map_sub,map_add]

def error (q : Query d H E) : ℕ :=
  ∑ k : Ax d E, atom r j (u.residual q k) (distance (u.residual q k))

theorem correct (q : Query d H E) (h : u.error r j q = 0) :
    (u.transform (project r j)).query q = u.query q := by
  unfold query
  refine sum_congr rfl ?_
  intro k _
  have l := single_le_sum (f := fun k => atom r j (u.residual q k) (distance (u.residual q k)))
    (fun _ _ => Nat.zero_le _) (mem_univ k)
  change _ ≤ u.error r j q at l
  rw [h] at l
  unfold term
  rw [transformed]
  by_cases hv : project r j (u.residual q k) = 0
  · have z := (dist_zero _).mp (Nat.eq_zero_of_le_zero (by simpa only [atom,if_pos hv] using l))
    rw [if_pos hv,if_pos z] <;> rfl
  · have v : u.residual q k ≠ 0 := fun e => hv (by rw [e,map_zero])
    rw [if_neg hv,if_neg v]

theorem error_bound (q : Query d H E) :
    u.error r j q ≤ Fintype.card E ^ d * n := by
  unfold error
  calc
    _ ≤ ∑ _k : Ax d E, n := sum_le_sum fun k _ => by
      unfold atom
      split
      · exact dist_bound _
      · exact Nat.zero_le _
    _ = _ := by simp [Ax,Fintype.card_fun]

theorem shrink (i : Fin s) (q : Query d H E) :
    MeanBound p 1 (u.error r i.val q) (fun m => u.error (Function.update r i m) (i.val+1) q) := by
  unfold error
  exact MeanBound.sum _ _ _ fun k _ => FilterRows.mean _ _ _ _ (dist_zero _).mpr

end Ink
end Tables
end Close.Outer
