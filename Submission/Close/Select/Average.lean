import Submission.Close.Select.Step

/-! One common affine menu suffices. At a common position the view
constraint alone gives the required estimate. At distinct positions
the uniform pair bound is available. -/
noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 8192
set_option maxRecDepth 4096
set_option maxHeartbeats 1200000
open scoped Classical
namespace Close.Choose
open Close.Color Close.Join Close.Join.Sheet Close.Score Word3 Word3.Rank Finset
open BOne.Mixed
namespace Coordinates

variable {p d h a b : ℕ} [Fact p.Prime] {H E U W : Type}
    [AddCommGroup H] [AddCommGroup E] [AddCommGroup U] [AddCommGroup W]
    (B : Coordinates p h a b H E U W)
    (L : Grid d H E U W)
    (u : Front p d h a) (v : Back p d h b)
variable {D : Type} {F V : D → Type} {J l : ℕ}
    (S : Sheet l J H E U D F V) (T : ℕ)

theorem view_mean (z : Views d V) (i : Fin (d*a)) :
    MeanBound p 1 (Close.Score.flag (B.watch L u S i.val z)) (fun m : Candidate p (d*h) =>
      Close.Score.flag (B.watch L (Function.update u i m) S (i.val+1) z)) := by
  apply flag_mean _ _ (fun m h => ((B.watch_next L u S m z i).mp h).1)
  refine (uniform p (d*h)).single (B.position d (Score.receiver S z).1)
    (B.frontGoal L (Score.receiver S z).1 (Score.receiver S z).2 i) _ ?_
  intro m hm
  exact ((B.watch_next L u S m z i).mp (mem_filter.mp hm).2).2

def denom (p : ℕ) (near : Bool) := if near then p else p^2

theorem front_mean (near : Bool) (z : Tickets d F V) (j : Ax d E) (i : Fin (d*a)) :
    MeanBound (denom p near) 1 (Close.Score.flag (B.towards L u S i.val z j ∧ distinction S near z))
      (fun m : Candidate p (d*h) =>
        Close.Score.flag (B.towards L (Function.update u i m) S (i.val+1) z j ∧ distinction S near z)) := by
  refine flag_mean _ _ (fun m h => ⟨((B.towards_next L u S m z j i).mp h.1).1,h.2⟩) ?_
  cases near
  · by_cases same : together S z
    · simp [distinction,same]
    · refine (uniform p (d*h)).pair (B.position d (Score.old S z)) (B.position d (dest S z).1)
        (B.frontGoal L (Score.old S z) (Score.receiver S (visible ∘ z)).2 i)
        (B.sumGoal L (lhs S z j) (Score.rhs S z j) (dest S z).2 i)
        _ ((B.position d).injective.ne same) ?_
      intro m hm
      exact ((B.towards_next L u S m z j i).mp ((@Finset.mem_filter _ _ (fun _ => Classical.propDecidable _) _ _).mp hm).2.1).2
  · refine (uniform p (d*h)).single (B.position d (Score.old S z))
      (B.frontGoal L (Score.old S z) (Score.receiver S (visible ∘ z)).2 i) _ ?_
    intro m hm
    exact ((B.towards_next L u S m z j i).mp ((@Finset.mem_filter _ _ (fun _ => Classical.propDecidable _) _ _).mp hm).2.1).2.1

theorem tail_mean (z : Tickets d F V) (j : Ax d E) (i : Fin (d*b)) :
    MeanBound p 1 (Close.Score.flag (B.pinned L u v S z j i.val ∧ distinction S false z))
      (fun m : Candidate p (d*h) =>
        Close.Score.flag (B.pinned L u (Function.update v i m) S z j (i.val+1) ∧ distinction S false z)) := by
  refine flag_mean _ _ (fun m h => ⟨((B.pinned_next L u v S m z j i).mp h.1).1,h.2⟩) ?_
  by_cases h : together S z
  · simp [distinction,h]
  · refine difference ((B.position d).injective.ne h)
      (B.tailGoal L (Score.old S z) (lhs S z j) (Score.rhs S z j) i) _ ?_
    intro m hm
    exact ((B.pinned_next L u v S m z j i).mp ((@Finset.mem_filter _ _ (fun _ => Classical.propDecidable _) _ _).mp hm).2.1).2

variable [Fintype D] [Fintype E] [∀ t, Fintype (F t)] [∀ t, Fintype (V t)]

theorem frontY_mean (i : Fin (d*a)) :
    MeanBound p 1 (B.frontY L u S T i.val) (fun m : Candidate p (d*h) =>
      B.frontY L (Function.update u i m) S T (i.val+1)) := by
  unfold frontY viewSum
  exact MeanBound.sum _ _ _ fun t _ => MeanBound.sum _ _ _ fun w _ => B.view_mean L u S _ i

theorem frontX_mean (near : Bool) (i : Fin (d*a)) :
    MeanBound (denom p near) 1 (B.frontX L u S T near i.val) (fun m : Candidate p (d*h) =>
      B.frontX L (Function.update u i m) S T near (i.val+1)) := by
  unfold frontX hitSum
  exact MeanBound.sum _ _ _ fun t _ => MeanBound.sum _ _ _ fun a _ =>
    MeanBound.sum _ _ _ fun w _ => MeanBound.sum _ _ _ fun j _ => B.front_mean L u S near _ j i

theorem tailX_mean (i : Fin (d*b)) :
    MeanBound p 1 (B.tailX L u v S T false i.val) (fun m : Candidate p (d*h) =>
      B.tailX L u (Function.update v i m) S T false (i.val+1)) := by
  unfold tailX hitSum
  exact MeanBound.sum _ _ _ fun t _ => MeanBound.sum _ _ _ fun a _ =>
    MeanBound.sum _ _ _ fun w _ => MeanBound.sum _ _ _ fun j _ => B.tail_mean L u v S _ j i

end Coordinates
end Close.Choose
