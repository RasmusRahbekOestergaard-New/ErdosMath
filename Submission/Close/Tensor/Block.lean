import Submission.Close.Tensor.Fold

/-! The local block with a shared header and a shared evaluation point.
All axes are finite. g is a signed weight table, which can have any
multiplicity. Header need not be injective or onto. -/
noncomputable section
open scoped Classical
namespace Close.Tensor
open Finset

abbrev Tensor (A C B : Type) := A → C → B → ℚ

def pre {A C B X Y : Type} [Fintype X] [Fintype Y]
    (L : X → A → ℚ) (R : Y → B → ℚ) (t : Tensor X C Y) : Tensor A C B :=
  fun a c b => ∑ x, L x a * ∑ y, R y b * t x c y

structure Block (P I O J K V : Type) where
  header : I → P
  g : I → O → J → K → V → ℚ

namespace Block

variable {P I O J K V F : Type} [Add V] [Fintype V] [Fintype F]
    [Fintype I] [Fintype J] [Fintype K]
    (M : Block P I O J K V) (u : Transform V F)

def raw : Tensor ((P × J) × V) (I × O) (K × V) :=
  fun a c b => delta (M.header c.1) a.1.1 * M.g c.1 c.2 a.1.2 b.1 (a.2+b.2)

def D (i : I) (o : O) (j : J) (k : K) (f : F) : ℚ :=
  ∑ v, M.g i o j k v * u.decode v f

/-- Structural zeros are enforced before the coefficient multiplication. -/
def shared : Tensor (F × I × J) (I × O) (F × K) :=
  fun a c b => if a.2.1 = c.1 then
    (if b.1 = a.1 then M.D u c.1 c.2 a.2.2 b.2 a.1 else 0) else 0

def L (x : F × I × J) (a : (P × J) × V) : ℚ :=
  if x.2.2 = a.1.2 then delta (M.header x.2.1) a.1.1 * u.eval x.1 a.2 else 0

def R (y : F × K) (b : K × V) : ℚ :=
  if y.2 = b.1 then u.eval y.1 b.2 else 0

theorem left_sum (a : (P × J) × V) (g : F × I × J → ℚ) :
    ∑ x, M.L u x a * g x =
      ∑ f, ∑ i, (delta (M.header i) a.1.1 * u.eval f a.2) * g (f,i,a.1.2) := by
  simp [L, Fintype.sum_prod_type, ite_mul]

theorem right_sum (b : K × V) (g : F × K → ℚ) :
    ∑ y, R u y b * g y = ∑ f, u.eval f b.2 * g (f,b.1) := by
  simp [R, Fintype.sum_prod_type, ite_mul]

theorem match_frequency (x : F × I × J) (c : I × O) (b : K × V) :
    ∑ y, R u y b * M.shared u x c y =
      if x.2.1 = c.1 then
        u.eval x.1 b.2 * M.D u c.1 c.2 x.2.2 b.1 x.1 else 0 := by
  rw [right_sum]
  by_cases e : x.2.1 = c.1 <;> simp [shared, e, mul_ite]

theorem decode (i : I) (o : O) (j : J) (k : K) (x y : V) :
    ∑ f, M.D u i o j k f * u.eval f x * u.eval f y = M.g i o j k (x+y) := by
  unfold D
  simp only [sum_mul]
  rw [sum_comm]
  calc
    _ = ∑ v, M.g i o j k v * delta (x+y) v := by
      refine sum_congr rfl fun v _ => ?_
      rw [← u.law, mul_sum]
      exact sum_congr rfl fun f _ => by ring
    _ = _ := select_delta (x+y) (M.g i o j k)

/-- Coefficient equality on the entire two-input basis. Precomposition
absorbs left duplication and both evaluation maps, at every block. -/
theorem identity : pre (M.L u) (R u) (M.shared u) = M.raw := by
  funext a c b
  unfold pre
  rw [left_sum]
  simp_rw [match_frequency]
  simp only [mul_ite, mul_zero, sum_ite_eq', mem_univ, if_true]
  unfold raw
  rw [← M.decode u, mul_sum]
  exact sum_congr rfl fun _ _ => by ring

/-- The shared tensor on arbitrary input arrays, in its three-sum form. -/
def applyShared (X : F × I × J → ℚ) (Y : F × K → ℚ) (c : I × O) : ℚ :=
  ∑ f, ∑ j, ∑ k, M.D u c.1 c.2 j k f * X (f,c.1,j) * Y (f,k)

theorem shared_sum (X : F × I × J → ℚ) (Y : F × K → ℚ) (c : I × O) :
    (∑ x, ∑ y, M.shared u x c y * X x * Y y) = M.applyShared u X Y c := by
  have inner (f : F) (j : J) (i : I) :
      (∑ y, M.shared u (f,i,j) c y * X (f,i,j) * Y y) =
        if i = c.1 then ∑ k, M.D u c.1 c.2 j k f * X (f,c.1,j) * Y (f,k) else 0 := by
    by_cases hi : i = c.1
    · subst i
      rw [Fintype.sum_prod_type, sum_comm]
      simp [shared, ite_mul]
    · simp [shared, hi]
  rw [Fintype.sum_prod_type]
  refine sum_congr rfl fun f _ => ?_
  rw [Fintype.sum_prod_type, sum_comm]
  refine sum_congr rfl fun j _ => ?_
  simp_rw [inner]
  simp

end Block
end Close.Tensor
