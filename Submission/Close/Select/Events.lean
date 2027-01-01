import Submission.Close.Select.Grid

/-! Scoring is independent of input weights. The same-position class
does not exclude equal row strings, equal high sources or diagonal
physical words. All three must be counted for the time bound. -/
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

abbrev Views (d : ℕ) (V : D → Type) := Ax d (Σ t, V t)
abbrev Tickets (d : ℕ) (F V : D → Type) := Ax d (PairLetter F V)

def kept (z : Views d V) := ∀ i, S.keep (z i) = true

def watch (r : ℕ) (z : Views d V) :=
  kept S z ∧ agrees r (B.projection u (Score.receiver S z).1)
    (B.frontGoal L (Score.receiver S z).1 (Score.receiver S z).2)

def towards (r : ℕ) (z : Tickets d F V) (j : Ax d E) :=
  B.watch L u S r (visible ∘ z) ∧
    agrees r (B.projection u (dest S z).1)
      (B.sumGoal L (lhs S z j) (Score.rhs S z j) (dest S z).2)

def together (z : Tickets d F V) := Score.old S z = (dest S z).1

def pinned (z : Tickets d F V) (j : Ax d E) (r : ℕ) :=
  B.towards L u S (d*a) z j ∧
    agrees r (B.residual v (Score.old S z) (dest S z).1)
      (B.tailGoal L (Score.old S z) (lhs S z j) (Score.rhs S z j))

theorem watch_iff (r : ℕ) (z : Views d V) :
    observed S (B.first L u) B.frontRule (Choose.modes d a r) z ↔ B.watch L u S r z :=
  and_congr_right fun _ => B.front_iff L u r _ _

theorem towards_iff (eq : Bool) (r : ℕ) (z : Tickets d F V) (j : Ax d E) :
    accepted S (B.first L u) B.frontRule (Choose.modes d a r) eq z j ↔
    B.towards L u S r z j ∧ (eq = true → together S z) := by
  rw [Score.accepted,B.watch_iff,compatible,B.pair_iff L u r (Score.lhs S z j) (Score.rhs S z j) (dest S z).1 (sub_add_cancel _ _)]
  change (_ ∧ _ ∧ _ ∧ ∀ _ : Fin d, True) ↔ ((_ ∧ _) ∧ _)
  exact ⟨fun h => ⟨⟨h.1,h.2.2.1⟩,h.2.1⟩,fun h =>
    ⟨h.1.1,h.2,h.1.2,fun _ => trivial⟩⟩

theorem complete_prefix {A : Type} [AddCommGroup A] (e : A ≃+ Dig p a) (x y : Ax d A) :
    (∀ i, partialEq e (Choose.modes d a (d*a) i) (x i) (y i)) ↔ ∀ i, x i = y i := by
  rw [prefix_iff,prefix_full,(flatten e d).injective.eq_iff,funext_iff]

theorem watch_all (r : ℕ) (z : Views d V) :
    observed S (B.shifted L u v) B.tailRule (Choose.modes d b r) z ↔
      B.watch L u S (d*a) z := by
  rw [← B.watch_iff]
  exact and_congr_right fun _ => (complete_prefix B.front _ _).symm

theorem supply_all (z : Tickets d F V) (j : Ax d E) :
    (∀ i, (dest S z).2 i = (B.shifted L u v).leftU (lhs S z j) i +
      (B.shifted L u v).rightU (Score.rhs S z j) i) ↔
      agrees (d*a) (B.projection u (dest S z).1)
        (B.sumGoal L (lhs S z j) (Score.rhs S z j) (dest S z).2) := by
  rw [← B.pair_iff L u (d*a) (lhs S z j) (Score.rhs S z j) (dest S z).1 (sub_add_cancel _ _)]
  exact (complete_prefix B.front _ ((B.first L u).leftU (lhs S z j) +
    (B.first L u).rightU (Score.rhs S z j))).symm

theorem pinned_iff (eq : Bool) (r : ℕ) (z : Tickets d F V) (j : Ax d E) :
    accepted S (B.shifted L u v) B.tailRule (Choose.modes d b r) eq z j ↔
    B.pinned L u v S z j r ∧ (eq = true → together S z) := by
  rw [Score.accepted,B.watch_all,compatible,B.tail_iff L u v r (Score.old S z) (Score.lhs S z j) (Score.rhs S z j) (dest S z).1
    (sub_add_cancel _ _)]
  have e := B.supply_all L u v S z j
  exact ⟨fun h => ⟨⟨⟨h.1,e.mp h.2.2.1⟩,h.2.2.2⟩,h.2.1⟩,fun h =>
    ⟨h.1.1.1,h.2,e.mpr h.1.1.2,h.1.2⟩⟩

end Coordinates
end Close.Choose
