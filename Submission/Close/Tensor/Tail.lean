import Submission.Close.Tensor.Integer

/-! Tail colors can be compiled into the same rank index. This allows a
single prefix split and one coordinate read per request in each batch.
A cross-block tail shift is permitted, because it is applied to inputs. -/
noncomputable section
open scoped Classical
namespace Close.Tensor
open Word3 Finset

variable {A C B W F : Type} [Add W] [Fintype F] {k r : ℕ}
    (u : Transform W F)

def withTail (T : Tensor A C B) : Tensor (A × W) (C × W) (B × W) :=
  fun a c b => T a.1 c.1 b.1 * delta (a.2+b.2) c.2

def first {X : Type} (x : Fin k → X × W) := fun i => (x i).1
def last {X : Type} (x : Fin k → X × W) := fun i => (x i).2

theorem tail_lift (T : Tensor A C B) (a : Fin k → A × W) (c : Fin k → C × W)
    (b : Fin k → B × W) :
    Table.lift (withTail T) a c b =
      Table.lift T (first a) (first c) (first b) * delta (last a + last b) (last c) := by
  rw [delta_pi]
  unfold Table.lift withTail
  rw [prod_mul_distrib]
  rfl

def flatten {Q : Type} [Fintype Q]
    (D : Factors (Fin k → A) (Fin k → C) (Fin k → B) Q) :
    Table.Linear ℚ A C B k (Fintype.card Q) where
  left i := D.left ((Fintype.equivFin Q).symm i)
  out i := D.out ((Fintype.equivFin Q).symm i)
  right i := D.right ((Fintype.equivFin Q).symm i)

theorem flatten_correct {Q : Type} [Fintype Q] {T : Tensor A C B}
    (D : Factors (Fin k → A) (Fin k → C) (Fin k → B) Q)
    (h : ∀ a c b, Table.lift T a c b = D.tensor a c b) :
    (flatten D).Represents T := by
  intro a c b
  rw [h]
  exact ((Fintype.equivFin Q).symm.sum_comp
    (fun i => D.left i a * D.out i c * D.right i b)).symm

def extendTail (D : Table.Linear ℚ A C B k r) :
    Factors (Fin k → A × W) (Fin k → C × W) (Fin k → B × W)
      (Fin r × (Fin k → F)) where
  left i a := D.left i.1 (first a) * (u.power (Fin k)).eval i.2 (last a)
  out i c := D.out i.1 (first c) * (u.power (Fin k)).decode (last c) i.2
  right i b := D.right i.1 (first b) * (u.power (Fin k)).eval i.2 (last b)

theorem extendTail_correct {D : Table.Linear ℚ A C B k r} {T : Tensor A C B}
    (h : D.Represents T) :
    (flatten (extendTail u D)).Represents (withTail T) := by
  apply flatten_correct
  intro a c b
  rw [tail_lift, h (first a) (first c) (first b),
    ← (u.power (Fin k)).law (last a) (last b) (last c), sum_mul_sum]
  unfold Factors.tensor
  rw [Fintype.sum_prod_type]
  exact sum_congr rfl fun i _ => sum_congr rfl fun f _ => by
    simp only [extendTail]
    ring

theorem tail_ranks (p d k r : ℕ) :
    Fintype.card (Fin r × (Fin k → Transform.Frequencies p d)) =
      r * (2*p-1)^(d*k) := by
  rw [Fintype.card_prod, Fintype.card_fun, Transform.frequency_count,
    Fintype.card_fin, Fintype.card_fin, pow_mul]

namespace Block
variable {P I O J K V G : Type} [Add V] [Fintype V] [Fintype G]
    [Fintype I] [Fintype J] [Fintype K] [Fintype P] [Fintype O] [Fintype W]
    (M : Block P I O J K V) (front : Transform V G)

def full (M : Block P I O J K V) (W : Type) [Add W] :
    Tensor (((P × J) × V) × W) ((I × O) × W) ((K × V) × W) :=
  withTail M.raw

/-- The rank before integer padding is exactly r * |F|^k. -/
theorem bundle {D : Table.Linear ℚ (G × I × J) (I × O) (G × K) k r}
    (h : D.Represents (M.shared front)) :
    (flatten (extendTail u (pull (M.L front) (R front) D))).Represents (M.full W) :=
  extendTail_correct u (M.absorb front h)

include front u in
theorem direct_full :
    ∃ R, 1 < R ∧ ∃ S : Word3.IntegerTable.Square
      (((P × J) × V) × W) ((I × O) × W) ((K × V) × W) R, S.Valid (M.full W) := by
  have h := (M.explicit front).power_correct 1
  rw [M.explicit_correct front] at h
  obtain ⟨S, hs⟩ := integerize_auto (extendTail_correct u h)
  exact ⟨_, radix_gt _ _, reindex S, reindex_valid hs⟩

end Block
end Close.Tensor
