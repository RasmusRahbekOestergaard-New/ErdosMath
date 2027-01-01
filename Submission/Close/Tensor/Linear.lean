import Submission.Close.Tensor.Block
import Submission.Word3.IntegerTable

/-! Absorption of the two input maps in a fixed rational power decomposition.
The sum is over whole input strings. Neither the inputs nor their supports
are required to be products of one-coordinate inputs. -/
noncomputable section
open scoped Classical
namespace Close.Tensor
open Finset Word3

variable {A C B X Y U : Type} [Fintype X] [Fintype Y] {k r : ℕ}

def axis (L : X → A → ℚ) (x : Fin k → X) (a : Fin k → A) : ℚ :=
  ∏ i, L (x i) (a i)

theorem lift_pre (L : X → A → ℚ) (R : Y → B → ℚ) (S : Tensor X C Y)
    (a : Fin k → A) (c : Fin k → C) (b : Fin k → B) :
    Table.lift (pre L R S) a c b =
      ∑ x, axis L x a * ∑ y, axis R y b * Table.lift S x c y := by
  unfold axis Table.lift pre
  rw [Fintype.prod_sum]
  refine sum_congr rfl fun x _ => ?_
  rw [Finset.prod_mul_distrib, Fintype.prod_sum]
  simp only [Finset.prod_mul_distrib]

theorem reorder [Fintype U] (l : X → ℚ) (g : Y → ℚ)
    (d : U → X → ℚ) (e : U → ℚ) (f : U → Y → ℚ) :
    (∑ x, l x * ∑ y, g y * ∑ i, d i x * e i * f i y) =
      ∑ i, (∑ x, l x * d i x) * e i * (∑ y, g y * f i y) := by
  conv_lhs =>
    simp only [Finset.mul_sum]
    arg 2
    ext x
    rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  refine sum_congr rfl fun i _ => ?_
  rw [Finset.sum_mul, Finset.sum_mul_sum]
  exact sum_congr rfl fun x _ => sum_congr rfl fun y _ => by ring

def pull (L : X → A → ℚ) (R : Y → B → ℚ)
    (D : Table.Linear ℚ X C Y k r) : Table.Linear ℚ A C B k r where
  left i a := ∑ x, axis L x a * D.left i x
  right i b := ∑ y, axis R y b * D.right i y
  out := D.out

theorem pull_correct (L : X → A → ℚ) (R : Y → B → ℚ)
    {D : Table.Linear ℚ X C Y k r} {S : Tensor X C Y} (h : D.Represents S) :
    (pull L R D).Represents (pre L R S) := by
  intro a c b
  rw [lift_pre]
  simp_rw [h _ _ _]
  exact reorder (fun x => axis L x a) (fun y => axis R y b)
    D.left (fun i => D.out i c) D.right

/-- A concrete rank list, indexed by any finite type. -/
structure Factors (A C B U : Type) where
  left : U → A → ℚ
  out : U → C → ℚ
  right : U → B → ℚ

namespace Factors
variable [Fintype U] (D : Factors A C B U)

def tensor : Tensor A C B :=
  fun a c b => ∑ i, D.left i a * D.out i c * D.right i b

def power (k : ℕ) : Table.Linear ℚ A C B k (Fintype.card (Fin k → U)) where
  left i a := axis D.left ((Fintype.equivFin (Fin k → U)).symm i) a
  out i c := axis D.out ((Fintype.equivFin (Fin k → U)).symm i) c
  right i b := axis D.right ((Fintype.equivFin (Fin k → U)).symm i) b

theorem power_correct (k : ℕ) : (D.power k).Represents D.tensor := by
  intro a c b
  unfold Table.lift tensor
  rw [Fintype.prod_sum]
  simp only [Finset.prod_mul_distrib]
  exact ((Fintype.equivFin (Fin k → U)).symm.sum_comp
    (fun i => axis D.left i a * axis D.out i c * axis D.right i b)).symm

end Factors

namespace Block
variable {P I O J K V F : Type} [Add V] [Fintype V] [Fintype F]
    [Fintype I] [Fintype J] [Fintype K]
    (M : Block P I O J K V) (u : Transform V F)

/-- A direct implementation with one product for each quadruple f,i,j,k.
This is an unconditional rank bound. A shorter verified decomposition of
the shared tensor can be substituted without changing the encoder. -/
def explicit : Factors ((P × J) × V) (I × O) (K × V) (F × I × J × K) where
  left q a := M.L u (q.1, q.2.1, q.2.2.1) a
  out q c := if q.2.1 = c.1 then M.D u c.1 c.2 q.2.2.1 q.2.2.2 q.1 else 0
  right q b := R u (q.1, q.2.2.2) b

theorem explicit_correct : (M.explicit u).tensor = M.raw := by
  funext a c b
  unfold Factors.tensor
  rw [Fintype.sum_prod_type]
  have h (f : F) :
      (∑ s : I × J × K,
        (M.explicit u).left (f,s) a * (M.explicit u).out (f,s) c *
          (M.explicit u).right (f,s) b) =
      delta (M.header c.1) a.1.1 *
        (M.D u c.1 c.2 a.1.2 b.1 f * u.eval f a.2 * u.eval f b.2) := by
    rw [Fintype.sum_prod_type]
    have e (i : I) :
        (∑ t : J × K, (M.explicit u).left (f,i,t) a * (M.explicit u).out (f,i,t) c *
          (M.explicit u).right (f,i,t) b) =
        if i = c.1 then delta (M.header i) a.1.1 *
          (M.D u c.1 c.2 a.1.2 b.1 f * u.eval f a.2 * u.eval f b.2) else 0 := by
      by_cases hi : i = c.1
      · rw [if_pos hi, Fintype.sum_prod_type]
        have row (j : J) :
            (∑ k : K, (M.explicit u).left (f,i,j,k) a * (M.explicit u).out (f,i,j,k) c *
              (M.explicit u).right (f,i,j,k) b) =
              (M.L u (f,i,j) a * M.D u c.1 c.2 j b.1 f) * u.eval f b.2 := by
          simp [explicit, hi, R, mul_ite]
        simp_rw [row]
        simp [L, ite_mul]
        <;> ring
      · simp [explicit, hi]
    simp_rw [e]
    simp
  simp_rw [h]
  rw [← mul_sum, M.decode u]
  rfl

theorem absorb {D : Table.Linear ℚ (F × I × J) (I × O) (F × K) k r}
    (h : D.Represents (M.shared u)) :
    (pull (M.L u) (R u) D).Represents M.raw := by
  rw [← M.identity u]
  exact pull_correct _ _ h

theorem explicit_count :
    Fintype.card (F × I × J × K) =
      Fintype.card F * Fintype.card I * Fintype.card J * Fintype.card K := by
  simp [Fintype.card_prod, mul_assoc]

end Block
end Close.Tensor
