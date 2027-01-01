import Submission.Close.Select.Totals

/-! Row i changes exactly one field equation for a view and one
additional equation for the supplier. The latter is on the sum of
the two supplier positions. -/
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

theorem update {n : ℕ} {A : Type} (w : Fin n → A) (i : Fin n) (m : A)
    (f : A → ZMod p) (goal : Dig p n) :
    agrees (i.val+1) (fun j => f (Function.update w i m j)) goal ↔
    agrees i.val (fun j => f (w j)) goal ∧ f m = goal i := by
  rw [prefix_step,Function.update_self]
  apply and_congr_left
  intro _
  unfold agrees
  apply forall_congr'
  intro j
  apply imp_congr_right
  intro h
  simp only [Function.update_of_ne (show j ≠ i from fun e => Nat.lt_irrefl _ (e ▸ h))]

variable (m : Candidate p (d*h))

def see (z : Views d V) (i : Fin (d*a)) :=
  evaluateAt m (B.position d (Score.receiver S z).1) =
    B.frontGoal L (Score.receiver S z).1 (Score.receiver S z).2 i

def give (z : Tickets d F V) (j : Ax d E) (i : Fin (d*a)) :=
  evaluateAt m (B.position d (dest S z).1) =
    B.sumGoal L (lhs S z j) (Score.rhs S z j) (dest S z).2 i

def agreeTail (z : Tickets d F V) (j : Ax d E) (i : Fin (d*b)) :=
  evaluateAt m (B.position d (dest S z).1) - evaluateAt m (B.position d (Score.old S z)) =
    B.tailGoal L (Score.old S z) (lhs S z j) (Score.rhs S z j) i

theorem watch_next (z : Views d V) (i : Fin (d*a)) :
    B.watch L (Function.update u i m) S (i.val+1) z ↔
      B.watch L u S i.val z ∧ B.see L S m z i := by
  unfold watch projection
  rw [update u i m (fun w => evaluateAt w (B.position d (Score.receiver S z).1)),← and_assoc]
  rfl

theorem towards_next (z : Tickets d F V) (j : Ax d E) (i : Fin (d*a)) :
    B.towards L (Function.update u i m) S (i.val+1) z j ↔
    B.towards L u S i.val z j ∧ B.see L S m (visible ∘ z) i ∧ B.give L S m z j i := by
  unfold towards
  rw [B.watch_next]
  unfold projection
  rw [update u i m (fun w => evaluateAt w (B.position d (dest S z).1))]
  exact ⟨fun h => ⟨⟨h.1.1,h.2.1⟩,h.1.2,h.2.2⟩,fun h =>
    ⟨⟨h.1.1,h.2.1⟩,h.1.2,h.2.2⟩⟩

theorem pinned_next (z : Tickets d F V) (j : Ax d E) (i : Fin (d*b)) :
    B.pinned L u (Function.update v i m) S z j (i.val+1) ↔
      B.pinned L u v S z j i.val ∧ B.agreeTail L S m z j i := by
  unfold pinned residual
  rw [update v i m (fun w => evaluateAt w (B.position d (dest S z).1) -
    evaluateAt w (B.position d (Score.old S z))),← and_assoc]
  rfl

end Coordinates
end Close.Choose
