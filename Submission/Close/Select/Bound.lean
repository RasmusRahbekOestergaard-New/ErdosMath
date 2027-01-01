import Submission.Close.Select.Greedy

/-! Deterministic upper bounds on all visits to the physical directory.
The right sides no longer depend on the input colors or weights. -/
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
variable [Fintype D] [Fintype E] [∀ t, Fintype (F t)] [∀ t, Fintype (V t)]

def initialViews (d : ℕ) := viewSum S T d (kept S)
def initialHits (d : ℕ) (near : Bool) :=
  hitSum S T d (fun z _ => kept S (visible ∘ z) ∧ distinction S near z)

def rightLimit (p a d : ℕ) := 6^(d*a) * initialViews S T d / p^(d*a)
def sameLimit (p a d : ℕ) := 6^(d*a) * initialHits S T d true / p^(d*a)
def crossLimit (p a b d : ℕ) :=
  2^(d*b) * (6^(d*a) * initialHits S T d false / (p^2)^(d*a)) / p^(d*b)

theorem view_limit :
    B.frontY L (B.chooseFront L S T) S T (d*a) ≤ rightLimit S T p a d := by
  apply (Nat.le_div_iff_mul_le (Nat.pow_pos (Fact.out : p.Prime).pos)).mpr
  have z := decay (B.testFront L S T) (fun r => B.frontY L r S T) p 6
    (fun w i => (B.front_chosen L w S T i).1)
  rw [B.initialY] at z
  exact z

theorem same_limit :
    B.frontX L (B.chooseFront L S T) S T true (d*a) ≤ sameLimit S T p a d := by
  apply (Nat.le_div_iff_mul_le (Nat.pow_pos (Fact.out : p.Prime).pos)).mpr
  have z := decay (B.testFront L S T) (fun r => B.frontX L r S T true) p 6
    (fun w i => (B.front_chosen L w S T i).2.1)
  rw [B.initialX] at z
  exact z

theorem far_limit :
    B.frontX L (B.chooseFront L S T) S T false (d*a) ≤
      6^(d*a) * initialHits S T d false / (p^2)^(d*a) := by
  apply (Nat.le_div_iff_mul_le (Nat.pow_pos (Nat.pow_pos (Fact.out : p.Prime).pos))).mpr
  have z := decay (B.testFront L S T) (fun r => B.frontX L r S T false) (p^2) 6
    (fun w i => (B.front_chosen L w S T i).2.2)
  rw [B.initialX] at z
  exact z

theorem back_limit :
    B.tailX L u (B.chooseBack L u S T) S T false (d*b)*p^(d*b) ≤
      2^(d*b)*B.frontX L u S T false (d*a) := by
  have z := decay (B.testBack L u S T) (fun r => B.tailX L u r S T false) p 2
    (fun w i => B.back_chosen L u w S T i)
  exact z.trans (Nat.mul_le_mul_left _ (B.tail_le L u _ S T false 0))

theorem final_views :
    Y S (B.shifted L u v) (exactRule U W) (endMode d) T = B.frontY L u S T (d*a) := by
  unfold Y views frontY viewSum
  refine sum_congr rfl fun t _ => sum_congr rfl fun z _ => flag_congr ?_
  exact B.watch_all L u v S 0 _

theorem final_hits :
    X S (B.shifted L u v) (exactRule U W) (endMode d) T false =
    B.tailX L u v S T true (d*b) + B.tailX L u v S T false (d*b) := by
  have eq := B.back_eq L u v S T false (d*b)
  rw [if_neg (by decide : ¬ false = true)] at eq
  apply Eq.trans _ eq
  apply sum_eq S T
  intro z j
  refine and_congr Iff.rfl (and_congr Iff.rfl (and_congr Iff.rfl ?_))
  let L' := B.shifted L u v
  exact (complete_prefix B.tail (L'.targetW (Score.old S z))
    (L'.leftW (lhs S z j) + L'.rightW (Score.rhs S z j))).symm

theorem selectedX :
    X S (B.selected L S T) (exactRule U W) (endMode d) T false ≤
      sameLimit S T p a d + crossLimit S T p a b d := by
  rw [selected,B.final_hits]
  apply Nat.add_le_add
  · exact (B.tail_le L _ _ S T true _).trans (B.same_limit L S T)
  · apply (Nat.le_div_iff_mul_le (Nat.pow_pos (Fact.out : p.Prime).pos)).mpr
    exact (B.back_limit L _ S T).trans (Nat.mul_le_mul_left _ (B.far_limit L S T))

variable [Fintype H] [Fintype U] [Fintype W] [∀ t, Nonempty (F t)] [∀ t, Nonempty (V t)]

def limit (W : Type) [Fintype W] (p a b d : ℕ) :=
  starts S W T d + Fintype.card E ^ d * rightLimit S T p a d +
    (sameLimit S T p a d + crossLimit S T p a b d)

theorem bound (h : Faithful S) :
    S.effort (B.selected L S T) T ≤ limit S T W p a b d := by
  apply (estimate S _ h T).trans
  apply Nat.add_le_add _ (B.selectedX L S T)
  refine Nat.add_le_add_left (Nat.mul_le_mul_left _ ?_) _
  rw [selected,B.final_views]
  exact B.view_limit L S T

end Coordinates
end Close.Choose
