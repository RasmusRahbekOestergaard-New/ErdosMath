import Mathlib.Algebra.Ring.Int.Defs
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.Polynomial.Eval.Degree
import Mathlib.Tactic.Abel
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset

/-! The signed layer kernel in GridLayout.md. The layer r is the first
subspace containing a displacement. Level 0 denotes the zero displacement.
All cutoffs are strict. The coefficient ring is the integers. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
open Polynomial
open scoped Classical
namespace Face.Kernel

def cut (T : ℕ) (p : ℤ[X]) : ℤ := ∑ j ∈ Finset.range T, p.coeff j

theorem cut_full {T : ℕ} {p : ℤ[X]} (h : p.natDegree < T) :
    cut T p = p.eval 1 := by
  simpa [cut] using (Polynomial.eval_eq_sum_range' h (1 : ℤ)).symm

theorem cut_small {T a : ℕ} (h : T ≤ a) (p : ℤ[X]) :
    cut T (X^a * p) = 0 := by
  unfold cut
  apply Finset.sum_eq_zero
  intro j hj
  rw [Polynomial.coeff_X_pow_mul',if_neg (not_le.mpr ((Finset.mem_range.mp hj).trans_le h))]

theorem cut_sum {I : Type*} [Fintype I] (T : ℕ) (p : I → ℤ[X]) :
    cut T (∑ i, p i) = ∑ i, cut T (p i) := by
  unfold cut
  simp only [Polynomial.finsetSum_coeff]
  rw [Finset.sum_comm]

def Q (J r : ℕ) : ℤ[X] := if r = 0 then 1 else 1 - X^(J-r)
def credit (J r : ℕ) : ℕ := if r = 0 then 0 else J-r

variable {I : Type*} [Fintype I]

def K (J T : ℕ) (r : I → ℕ) : ℤ := cut T (∏ i, Q J (r i))

theorem origin (J : ℕ) {T : ℕ} (hT : 0 < T) :
    K J T (fun _ : I => 0) = 1 := by
  have h : (1 : ℤ[X]).natDegree < T := by simpa using hT
  simpa [K,Q] using (show cut T (1 : ℤ[X]) = 1 from
    (cut_full h).trans (by simp))

theorem degree_Q (J r : ℕ) : (Q J r).natDegree ≤ credit J r := by
  by_cases h : r = 0
  · simp [Q,credit,h]
  · rw [Q,if_neg h,credit,if_neg h]
    exact (Polynomial.natDegree_sub_le _ _).trans (by simp)

/-- A nonzero active displacement has enough total credit to pay for the
filter. There is no uniform-distribution assumption on the active set. -/
theorem active_support {J T : ℕ} {r : I → ℕ}
    (ha : ∃ i, r i ≠ 0) (hk : K J T r ≠ 0) :
    T ≤ ∑ i, credit J (r i) := by
  by_contra hn
  have hd : (∏ i, Q J (r i)).natDegree < T :=
    lt_of_le_of_lt ((Polynomial.natDegree_prod_le Finset.univ (fun i => Q J (r i))).trans
      (Finset.sum_le_sum fun i _ => degree_Q J (r i))) (lt_of_not_ge hn)
  obtain ⟨i,hi⟩ := ha
  apply hk
  rw [K,cut_full hd,Polynomial.eval_prod]
  exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [Q,hi])

/-- The J-th (whole-space) term cancels. Only levels 0 through J-1 occur. -/
def tail (J i : ℕ) : ℤ[X] := if i = 0 then 0 else X^(J-i)
def D (J i : ℕ) : ℤ[X] := tail J (i+1) - tail J i

theorem D_eq {J i : ℕ} (hi : i < J) :
    D J i = X^(J-i-1) * (if i = 0 then 1 else 1-X) := by
  by_cases h : i = 0
  · subst i
    simp [D,tail]
  · have e : J-i = J-i-1+1 := by omega
    have e' : J-(i+1) = J-i-1 := by omega
    simp only [D,tail,if_neg h,if_neg (Nat.succ_ne_zero i),e']
    rw [show (X : ℤ[X])^(J-i) = X^(J-i-1)*X from by
      conv_lhs => rw [e,pow_succ]]
    rw [mul_sub,mul_one]

theorem local_expansion {J r : ℕ} (hJ : 0 < J) (hr : r ≤ J) :
    Q J r = ∑ i : Fin J, if r ≤ i.val then D J i.val else 0 := by
  let g (i : ℕ) := if r ≤ i then tail J i - tail J r else 0
  have step (i : ℕ) : (if r ≤ i then D J i else 0) = g (i+1) - g i := by
    by_cases h : r ≤ i
    · have he : r ≤ i+1 := by omega
      simp only [g,D,if_pos h,if_pos he]
      abel
    · by_cases he : r ≤ i+1
      · have eq : r = i+1 := by omega
        subst r
        simp [g]
      · simp [g,h,he]
  have g0 : g 0 = 0 := by
    by_cases h : r=0
    · simp [g,h]
    · simp [g,show ¬r ≤ 0 by omega]
  have gJ : g J = Q J r := by
    by_cases e : r = 0 <;> simp [g,hr,tail,hJ.ne',Q,e]
  symm
  calc
    _ = ∑ i : Fin J, (g (i.val+1) - g i.val) :=
      Finset.sum_congr rfl (fun i _ => step i.val)
    _ = ∑ i ∈ Finset.range J, (g (i+1) - g i) :=
      Fin.sum_univ_eq_sum_range (fun i => g (i+1) - g i) J
    _ = _ := by rw [Finset.sum_range_sub,g0,gJ,sub_zero]

def B {J : ℕ} (T : ℕ) (σ : I → Fin J) : ℤ :=
  cut T (∏ i, D J (σ i).val)

/-- Indicator of membership in a product of subspaces. -/
def inside {J : ℕ} (r : I → ℕ) (σ : I → Fin J) : Prop := ∀ i, r i ≤ (σ i).val

theorem expansion {J : ℕ} (hJ : 0 < J) (T : ℕ) (r : I → ℕ) (hr : ∀ i, r i ≤ J) :
    K J T r = ∑ σ : I → Fin J, if inside r σ then B T σ else 0 := by
  let f (i : I) (j : Fin J) : ℤ[X] := if r i ≤ j.val then D J j.val else 0
  have hprod : (∏ i, Q J (r i)) = ∑ σ : I → Fin J, ∏ i, f i (σ i) := by
    rw [← Fintype.prod_sum (κ := fun _ : I => Fin J) f]
    exact Finset.prod_congr rfl (fun i _ => local_expansion hJ (hr i))
  rw [K,hprod,cut_sum]
  apply Finset.sum_congr rfl
  intro σ _
  by_cases ha : inside r σ
  · rw [if_pos ha]
    unfold B
    apply congrArg (cut T)
    exact Finset.prod_congr rfl (fun i _ => if_pos (ha i))
  · rw [if_neg ha]
    unfold inside at ha
    obtain ⟨i,hi⟩ := not_forall.mp ha
    have h0 : (∏ t, f t (σ t)) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ i) (if_neg hi)
    rw [h0]
    simp [cut]

end Face.Kernel
