import Submission.Close.Outer.Stream

/-! A linear prefix projection. It has s output coordinates even on
the very first trial, with unused rows set to zero. A surviving
nonzero residual of any integer weight loses a factor p/2 per row. -/
noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 8192
set_option maxRecDepth 4096
set_option maxHeartbeats 1200000
open scoped Classical
namespace Close.Outer
open Word3 Word3.Ram BOne.Arrays Close.Choose
open Word3.Rank Finset BOne.MenuCode
namespace FilterRows
variable {p d s : ℕ} [Fact p.Prime]

def project (r : Plan p d s) (j : ℕ) : Dig p d →+ Dig p s where
  toFun z i := if i.val < j then linear r z i else 0
  map_zero' := by funext i; simp
  map_add' x y := by
    funext i
    by_cases h : i.val < j <;> simp [h]

theorem zero_iff (r : Plan p d s) (j : ℕ) (z : Dig p d) :
    project r j z = 0 ↔ agrees j (linear r z) 0 := by
  constructor
  · intro h i hi
    have v := congrFun h i
    change (if i.val < j then linear r z i else 0) = _ at v
    rwa [if_pos hi] at v
  · intro h
    funext i
    change (if i.val < j then linear r z i else 0) = 0
    split
    · exact h i (by assumption)
    · rfl

theorem next_iff (r : Plan p d s) (i : Fin s) (m : Candidate p d) (z : Dig p d) :
    project (Function.update r i m) (i.val+1) z = 0 ↔
      project r i.val z = 0 ∧ evaluateAt m z - evaluateAt m 0 = 0 := by
  rw [zero_iff,zero_iff]
  exact Coordinates.update r i m (fun v => evaluateAt v z - evaluateAt v 0) 0

def atom (r : Plan p d s) (j : ℕ) (z : Dig p d) (w : ℕ) :=
  if project r j z = 0 then w else 0

theorem entry (r : Plan p d s) (z : Dig p d) (w : ℕ) : atom r 0 z w = w :=
  if_pos ((zero_iff r 0 z).mpr (prefix_zero _ _))

theorem mean (r : Plan p d s) (i : Fin s) (z : Dig p d) (w : ℕ)
    (hz : z = 0 → w = 0) :
    MeanBound p 1 (atom r i.val z w) (fun m =>
      atom (Function.update r i m) (i.val+1) z w) := by
  by_cases h : z = 0
  · simp [atom,hz h,MeanBound]
  have u := flag_mean (q := p) (project r i.val z = 0)
    (fun m : Candidate p d => project (Function.update r i m) (i.val+1) z = 0)
    (fun m e => ((next_iff r i m z).mp e).1)
    (difference (Ne.symm h) 0 _ (fun m hm => ((next_iff r i m z).mp ((@Finset.mem_filter _ _ (fun _ => Classical.propDecidable _) _ _).mp hm).2).2))
  simpa only [atom,Score.flag,mul_ite,mul_one,mul_zero] using u.scale w

abbrev Cost (p d s : ℕ) := Plan p d s → ℕ → ℕ

def Good (u : Cost p d s) :=
  ∀ r (i : Fin s), MeanBound p 1 (u r i.val) (fun m => u (Function.update r i m) (i.val+1))

def test (u : Cost p d s) : Test p d s :=
  fun r i m => decide (u (Function.update r i m) (i.val+1)*p ≤ 2*u r i.val)

def select (u : Cost p d s) := walk (test u) s

theorem bound {u : Cost p d s} (h : Good u) :
    u (select u) s * p^s ≤ 2^s * u (fun _ => (0,0)) 0 := by
  apply decay (test u) u p 2
  intro r i
  apply of_decide_eq_true
  apply passes (test u r i)
  obtain ⟨m,hm⟩ := one_choice (h r i)
  exact ⟨m,decide_eq_true hm⟩

end FilterRows
end Close.Outer
