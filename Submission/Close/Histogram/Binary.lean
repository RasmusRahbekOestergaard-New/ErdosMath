import Submission.Close.Screen.Reduction
import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
import Mathlib.Data.Fintype.Powerset

/-! Exact counts on a masked word. Only bits in the given set
participate in the local binomial law. -/
noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 8192
set_option maxRecDepth 4096
set_option maxHeartbeats 1200000
open scoped Classical
namespace Close.Histogram
open Close.Physical Close.Physical.Nine Close.Space Finset
open Shape

variable {A : Type} [Fintype A]

def ones (x : A → Bool) := (univ.filter fun i => x i = true).card

def subsets (A : Type) [Fintype A] : (A → Bool) ≃ Finset A where
  toFun x := univ.filter fun i => x i = true
  invFun s i := decide (i ∈ s)
  left_inv x := by funext i; cases h : x i <;> simp [h]
  right_inv s := by ext i; simp

theorem binary_sum [DecidableEq A] (f : ℕ → ℝ) :
    ∑ x : A → Bool, f (ones x) =
      ∑ j ∈ range (Fintype.card A + 1), ((Fintype.card A).choose j : ℝ) * f j := by
  calc
    _ = ∑ s : Finset A, f s.card := (subsets A).sum_comp (fun s => f s.card)
    _ = _ := by
      rw [← powerset_univ,sum_powerset]
      simp_rw [sum_powersetCard _ _ f,card_univ,nsmul_eq_mul]

def select (s : Finset A) (x : A → Bool) (j : A) := if j ∈ s then x j else false

theorem restrict_count (s : Finset A) (x : A → Bool) :
    ones (select s x) = ones (fun j : ↥s => x j.val) := by
  have eq : (univ.filter fun j => select s x j = true) =
      s.filter (fun j => x j = true) := by
    ext j
    by_cases h : j ∈ s <;> simp [select,h]
  unfold ones
  rw [eq,card_filter,card_filter]
  exact sum_subtype s (p := (· ∈ s)) (fun _ => Iff.rfl) (fun j => if x j then 1 else 0)

theorem ones_le (s : Finset A) (x : A → Bool) : ones (select s x) ≤ s.card := by
  rw [restrict_count]
  exact le_trans (card_filter_le _ _) (by rw [card_univ,Fintype.card_coe])

theorem masked_sum (s : Finset A) (f : ℕ → ℝ)
    (hf : ∑ j ∈ range (s.card+1), (s.card.choose j : ℝ)*f j = 2^s.card) :
    ∑ x : A → Bool, f (ones (select s x)) = (Fintype.card (A → Bool) : ℝ) := by
  let p := fun j => j ∈ s
  let F := fun x : A → Bool => f (ones (select s x))
  have e := (Cut.equiv p).sum_comp F
  have one (x : Cut.Missing p) (y : Cut.View p) :
      F (Cut.equiv p (x,y)) = f (ones x) := by
    unfold F
    rw [restrict_count]
    exact congrArg (fun z => f (ones z)) (Cut.restore_left p x y)
  rw [← show ∑ z, F (Cut.equiv p z) = ∑ x, f (ones (select s x)) from e,
    Fintype.sum_prod_type]
  simp_rw [one,sum_const,card_univ,nsmul_eq_mul]
  rw [← mul_sum]; erw [binary_sum (A := {i // p i}) f]
  have m : Fintype.card {i // p i} = s.card := Fintype.card_coe s
  have a := Fintype.card_congr (Cut.equiv p)
  rw [Fintype.card_prod] at a; unfold Cut.Missing at a; rw [Fintype.card_fun,Fintype.card_bool,m] at a
  have b : (univ.filter p) = s := by ext i; simp [p]
  rw [m,hf,← a,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,mul_comm]

end Close.Histogram
