import Submission.Close.Cover.Distinct

/-! A score is positive exactly when some covered triple with three
different indices matches the field target, irrespective of repeated
values. In particular cancellation cannot change the verdict. -/
noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 8192
set_option maxRecDepth 4096
set_option maxHeartbeats 1200000
open scoped Classical
namespace Close.Outer
open Word3 Word3.Ram BOne.Arrays Close.Choose
open Close.Outer.Tables Word3.Rank Finset
namespace Cover
open FilterRows

variable {p n s b : ℕ} [Fact p.Prime]
    (x : Fin n → Dig p s) (r : Plan p s b) (j : ℕ)

namespace Bin
variable (target : Dig p s)

open Distinct

def scoreAt (v : Product) :=
  coeff v * value x r target (Distinct.a v) (Distinct.b v) (Distinct.c v)

def score := ∑ v, scoreAt x r target v

def contribution (i j k : Fin n) :=
  if passes x r target i j k then square i.val j.val k.val else 0

theorem total_score :
    score x r target = ∑ i, ∑ j, ∑ k, contribution x r target i j k := by
  unfold score scoreAt value
  simp_rw [mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  rw [sum_comm]
  apply sum_congr rfl
  intro j _
  rw [sum_comm]
  apply sum_congr rfl
  intro k _
  by_cases h : passes x r target i j k
  · simp only [contribution,if_pos h]
    exact expansion _ _ _
  · simp [contribution,h]

theorem nonneg (i j k : Fin n) : 0 ≤ contribution x r target i j k := by
  unfold contribution square
  split
  · exact sq_nonneg _
  · exact le_rfl

theorem score_nonneg : 0 ≤ score x r target := by
  rw [total_score]
  exact sum_nonneg fun _ _ => sum_nonneg fun _ _ => sum_nonneg fun _ _ => nonneg _ _ _ _ _ _

def Wins :=
  ∃ i j k, i ≠ j ∧ j ≠ k ∧ i ≠ k ∧ passes x r target i j k

theorem score_pos : 0 < score x r target ↔ Wins x r target := by
  rw [total_score,exists_pos (fun _ => sum_nonneg fun _ _ => sum_nonneg fun _ _ =>
    nonneg _ _ _ _ _ _)]
  unfold Wins
  apply exists_congr
  intro i
  rw [exists_pos (fun _ => sum_nonneg fun _ _ => nonneg _ _ _ _ _ _)]
  apply exists_congr
  intro j
  rw [exists_pos (nonneg x r target i j)]
  apply exists_congr
  intro k
  by_cases h : passes x r target i j k <;>
    simp [contribution,h,Distinct.test,and_assoc]

end Bin
end Cover
end Close.Outer
