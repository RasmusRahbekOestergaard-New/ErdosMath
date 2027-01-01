import Submission.Close.Score.Bill

/-! Sum physical choices *inside* the local coefficient. The global
inputs can be arbitrary predicates on whole words. Only the small
relation between one witness and three letters is raised to a power. -/
noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 8192
set_option maxRecDepth 4096
set_option maxHeartbeats 1200000
open scoped Classical
namespace Close.Score
open Close.Color Close.Join Close.Join.Sheet Face.Rows Face.Rows.Table BOne.Mixed Finset

theorem flags {A : Type} [Fintype A] (p : A → Prop) :
    (∏ i, (flag (p i) : ℤ)) = (flag (∀ i, p i) : ℤ) := by
  by_cases h : ∀ i, p i
  · simp [flag,h]
  · obtain ⟨i,hi⟩ := not_forall.mp h
    rw [prod_eq_zero (mem_univ i) (by simp [flag,hi])]
    simp [flag,h]

theorem gate_product (p q r s : Prop) :
    (flag p : ℤ) * (flag s * (flag q : ℤ) * (flag r : ℤ)) =
      (flag (p ∧ q ∧ r ∧ s) : ℤ) := by
  by_cases a : p <;> by_cases b : q <;> by_cases c : r <;> by_cases d : s <;>
    simp [flag,a,b,c,d]

abbrev Triple (d : ℕ) (O A : Type) := Ax d O × Ax d A × Ax d A

structure Select (d : ℕ) (O A : Type) where
  out : Ax d O → Prop
  left : Ax d A → Prop
  right : Ax d A → Prop

variable {I O A : Type} [Fintype I] [Fintype O] [Fintype A] {d : ℕ}
    (p : I → A → O → A → Prop) (u : Select d O A)

def table (a : A) (o : O) (b : A) : ℤ := ∑ i, (flag (p i a o b) : ℤ)

def allTests (z : Ax d I) (t : Triple d O A) :=
  u.out t.1 ∧ u.left t.2.1 ∧ u.right t.2.2 ∧
    ∀ i, p (z i) (t.2.1 i) (t.1 i) (t.2.2 i)

def census (z : Ax d I) := ∑ t, flag (allTests p u z t)

def contraction (T : A → O → A → ℤ) (a : Ax d A → ℤ) (c : Ax d O → ℤ) (b : Ax d A → ℤ) :=
  ∑ o, c o * Dense.evalInt T a b o

def bit {Y : Type} (q : Y → Prop) (y : Y) : ℤ := flag (q y)

def evaluate := contraction (table p) (bit u.left) (bit u.out) (bit u.right)

theorem local_power (a : Ax d A) (o : Ax d O) (b : Ax d A) :
    ∏ i, table p (a i) (o i) (b i) =
    ∑ z : Ax d I, (flag (∀ i, p (z i) (a i) (o i) (b i)) : ℤ) := by
  unfold table
  rw [Fintype.prod_sum]
  exact sum_congr rfl fun z _ => flags _

theorem exchange : evaluate p u = (∑ z : Ax d I, census p u z : ℕ) := by
  unfold evaluate contraction Dense.evalInt census
  simp only [Nat.cast_sum]
  conv_rhs =>
    rw [sum_comm,Fintype.sum_prod_type]
  refine sum_congr rfl fun o _ => ?_
  rw [mul_sum,Fintype.sum_prod_type]
  refine sum_congr rfl fun a _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun b _ => ?_
  rw [local_power,sum_mul,sum_mul,mul_sum]
  exact sum_congr rfl fun z _ => gate_product _ _ _ _

theorem tally {A B : Type} [Fintype A] [Fintype B] (test : A → Prop) (good : B → Prop)
    (pack : B → A) (read : A → B)
    (recover : ∀ a, test a → pack (read a) = a)
    (inverse : ∀ b, read (pack b) = b)
    (ok : ∀ b, test (pack b) ↔ good b) :
    ∑ a, flag (test a) = ∑ b, flag (good b) := by
  have h : ((univ : Finset A).filter test).card = ((univ : Finset B).filter good).card := by
    apply card_bij (fun a _ => read a)
    · intro a ha
      have k := (mem_filter.mp ha).2
      exact mem_filter.mpr ⟨mem_univ _,(ok _).mp (by rwa [recover a k])⟩
    · intro a ha b hb e
      exact (recover a (mem_filter.mp ha).2).symm.trans
        ((congrArg pack e).trans (recover b (mem_filter.mp hb).2))
    · intro b hb
      exact ⟨pack b,mem_filter.mpr ⟨mem_univ _,(ok b).mpr (mem_filter.mp hb).2⟩,inverse b⟩
  simpa only [Finset.card_filter,flag] using h

end Close.Score
