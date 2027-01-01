import Submission.Close.Types.Classes

/-! Shift one observation from one class of colors to another.
Double-count pointed words, keeping the ratio in multiplicative
form so zero probabilities cause no division. -/
noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 8192
set_option maxRecDepth 4096
set_option maxHeartbeats 1200000
open scoped Classical
namespace Close.Types
open Finset Function

variable {I S K : Type} [Fintype I] (g : I → S) (w : S → K → ℝ)
variable [Fintype K] (hw : ∀ s k, 0 ≤ w s k)

theorem slice_image (h : S → K → ℕ) (s : S) (a b : K) {i : I} (hi : i ∈ block g s) :
    (slice g h i a).image (fun x => update x i b) ⊆ slice g (move h s a b) i b := by
  intro y hy
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
  obtain ⟨e,e'⟩ := mem_filter.mp hx
  apply mem_filter.mpr
  refine ⟨mem_filter.mpr ⟨mem_univ _,?_⟩,update_self ..⟩
  rw [moved,(mem_filter.mp e).2,(mem_filter.mp hi).2,e']

theorem inject (h : S → K → ℕ) (a b : K) (i : I) :
    Set.InjOn (fun x : I → K => update x i b) (slice g h i a : Set (I → K)) := by
  intro x hx y hy he
  funext j
  by_cases hji : j = i
  · rw [hji,(mem_filter.mp hx).2,(mem_filter.mp hy).2]
  · simpa only [update_of_ne hji] using congrFun he j

include hw in
theorem charged (h : S → K → ℕ) (s : S) (a b : K) {i : I} (hi : i ∈ block g s) :
    (∑ x ∈ slice g h i a, mass g w x) * w s b ≤
      (∑ x ∈ slice g (move h s a b) i b, mass g w x) * w s a := by
  calc
    _ = (∑ y ∈ (slice g h i a).image (fun x => update x i b), mass g w y) * w s a := by
      rw [sum_image (inject g h a b i),sum_mul,sum_mul]
      refine sum_congr rfl fun x hx => ?_
      have e := change_one g w x i b
      rw [(mem_filter.mp hi).2,(mem_filter.mp hx).2] at e
      exact e
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (sum_le_sum_of_subset_of_nonneg (slice_image g h s a b hi)
        (fun _ _ _ => mass_nn g w hw _)) (hw s a)

include hw in
theorem improve (h : S → K → ℕ) (s : S) (a b : K) (hne : a ≠ b) :
    prob g w h * ((h s a : ℝ) * w s b) ≤
      prob g w (move h s a b) * (((h s b : ℝ)+1) * w s a) := by
  have e := sum_le_sum (s := block g s) (fun _ hi => charged g w hw h s a b hi)
  rw [← sum_mul,← sum_mul,incidence,incidence,mul_assoc,mul_assoc] at e
  simpa only [show move h s a b s b = h s b + 1 by simp [move,hne],
    Nat.cast_add,Nat.cast_one] using e

/-- Targets are integer expectations. -/
def Center (n : S → K → ℕ) :=
  ∀ s k, (n s k : ℝ) = ((block g s).card : ℝ) * w s k

theorem center_sum (unit : ∀ s, ∑ k, w s k = 1) {n : S → K → ℕ}
    (hn : Center g w n) (s : S) :
    ∑ k, n s k = (block g s).card := by
  apply Nat.cast_injective (R := ℝ)
  rw [Nat.cast_sum]
  simp_rw [hn s]
  rw [← mul_sum,unit,mul_one]

include hw in
theorem gap {n : S → K → ℕ} (hn : Center g w n)
    (h : S → K → ℕ) (s : S) (a b : K) (ha : n s a < h s a) (hb : h s b < n s b) :
    ((h s b : ℝ)+1) * w s a < (h s a : ℝ) * w s b := by
  have u : (n s a : ℝ) < h s a := by exact_mod_cast ha
  have v : (h s b : ℝ)+1 ≤ n s b := by exact_mod_cast Nat.succ_le_of_lt hb
  have t : 0 < (n s b : ℝ) := Nat.cast_pos.mpr (Nat.zero_le _ |>.trans_lt hb)
  rw [hn s b] at t
  have p : 0 < w s b := pos_of_mul_pos_right t (by positivity)
  calc
    _ ≤ (n s b : ℝ) * w s a := mul_le_mul_of_nonneg_right v (hw s a)
    _ = (n s a : ℝ) * w s b := by rw [hn s a,hn s b]; ring
    _ < _ := mul_lt_mul_of_pos_right u p

end Close.Types
