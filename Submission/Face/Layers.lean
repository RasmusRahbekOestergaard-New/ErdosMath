import Submission.Face.Kernel
import Submission.Face.Correction
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Positivity

/-! Simultaneous upper and lower support constraints on the coset expansion,
and the deterministic weighted inequality for active displacements. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1300000
open Polynomial
open scoped Classical

namespace Face.Kernel
variable {I : Type*} [Fintype I] {J T : ℕ}

def deficit (σ : I → Fin J) : ℕ := ∑ i, (J - (σ i).val)
def baseDegree (σ : I → Fin J) : ℕ := ∑ i, (J - (σ i).val - 1)

theorem deficit_eq (σ : I → Fin J) :
    deficit σ = baseDegree σ + Fintype.card I := by
  calc
    _ = ∑ i, (J - (σ i).val - 1 + 1) := by
      apply Finset.sum_congr rfl
      intro i _
      have h := (σ i).isLt
      omega
    _ = _ := by rw [Finset.sum_add_distrib]; simp [baseDegree]

theorem degree_D (i : Fin J) : (D J i.val).natDegree ≤ J - i.val := by
  unfold D
  apply (Polynomial.natDegree_sub_le _ _).trans
  apply max_le
  · simp [tail] <;> omega
  · by_cases hi : i.val = 0 <;> simp [tail,hi]

theorem layers_low (σ : I → Fin J) (hT : T ≤ J * Fintype.card I) (hb : B T σ ≠ 0) :
    T ≤ deficit σ := by
  by_contra hn
  have lt := lt_of_not_ge hn
  have hsome : ∃ i, (σ i).val ≠ 0 := by
    by_contra h
    have h0 (i : I) : (σ i).val = 0 := by
      by_contra he
      exact h ⟨i,he⟩
    have eq : deficit σ = J * Fintype.card I := by simp [deficit,h0,Nat.mul_comm]
    rw [eq] at lt
    exact (not_lt_of_ge hT) lt
  obtain ⟨i,hi⟩ := hsome
  have hd : (∏ i, D J (σ i).val).natDegree < T :=
    lt_of_le_of_lt ((Polynomial.natDegree_prod_le Finset.univ
      (fun t => D J (σ t).val)).trans (Finset.sum_le_sum fun t _ => degree_D (σ t))) lt
  apply hb
  rw [B,cut_full hd,Polynomial.eval_prod]
  apply Finset.prod_eq_zero (Finset.mem_univ i)
  rw [D_eq (σ i).isLt]
  simp [hi]

theorem layers_high (σ : I → Fin J) (hb : B T σ ≠ 0) :
    deficit σ < T + Fintype.card I := by
  have he : (∏ i, D J (σ i).val) = X^(baseDegree σ) *
      ∏ i, (if (σ i).val = 0 then 1 else 1-X : ℤ[X]) := by
    calc
      _ = ∏ i, (X^(J-(σ i).val-1) *
          (if (σ i).val = 0 then 1 else 1-X : ℤ[X])) :=
        Finset.prod_congr rfl (fun i _ => D_eq (σ i).isLt)
      _ = _ := by rw [Finset.prod_mul_distrib,Finset.prod_pow_eq_pow_sum] <;> rfl
  have h : baseDegree σ < T := by
    by_contra hn
    apply hb
    rw [B,he,cut_small (le_of_not_gt hn)]
  rw [deficit_eq]
  omega

theorem layer_window (σ : I → Fin J) (hT : T ≤ J * Fintype.card I) (hb : B T σ ≠ 0) :
    T ≤ deficit σ ∧ deficit σ < T + Fintype.card I :=
  ⟨layers_low σ hT hb,layers_high σ hb⟩

/-- The same inequality applies to counts, views, missing strings, and
same-position matches. A flag-selection argument must provide the local
weighted sum. -/
theorem weighted {A : Type*} [Fintype A] (r : A → ℕ) (w : A → ℝ)
    (hw : ∀ a, 0 ≤ w a) (g : ℝ) (hg : 1 ≤ g)
    (s : Finset (I → A)) (ha : ∀ d ∈ s, ∃ i, r (d i) ≠ 0)
    (hk : ∀ d ∈ s, K J T (fun i => r (d i)) ≠ 0) :
    g^T * (∑ d ∈ s, ∏ i, w (d i)) ≤
      (∑ a, g ^ credit J (r a) * w a) ^ Fintype.card I := by
  have hg' : 0 ≤ g := zero_le_one.trans hg
  let f (a : A) := g ^ credit J (r a) * w a
  have hf (a : A) : 0 ≤ f a := mul_nonneg (pow_nonneg hg' _) (hw a)
  calc
    _ ≤ ∑ d ∈ s, ∏ i, f (d i) := by
      rw [Finset.mul_sum]
      apply Finset.sum_le_sum
      intro d hd
      have h : T ≤ ∑ i, credit J (r (d i)) :=
        active_support (r := fun i => r (d i)) (ha d hd) (hk d hd)
      unfold f
      rw [Finset.prod_mul_distrib,Finset.prod_pow_eq_pow_sum]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hg h)
        (Finset.prod_nonneg fun i _ => hw (d i))
    _ ≤ ∑ d : I → A, ∏ i, f (d i) :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
        (fun d _ _ => Finset.prod_nonneg fun i _ => hf (d i))
    _ = ∏ _i : I, ∑ a, f a :=
      (Fintype.prod_sum (κ := fun _ : I => A) (fun _ a => f a)).symm
    _ = _ := by simp [f]

end Face.Kernel

namespace Face.Rows.Table
variable {H E U W V I : Type*} [AddCommGroup H] [AddCommGroup E]
    [AddCommGroup U] [AddCommGroup W] [Fintype E] [Fintype V] [Fintype I]

/-- Connect the actual signed polynomial to the correction identity. Outside
the receiver's orbit a coefficient is zero. Designated labels, including
those at points with a stabilizer, enter through the supplied levels. -/
theorem correct_kernel (L : Table (H × E) U W) (r : V → Row H E U) (y : V → H)
    (l view : V → Row H E U) (v : V) (J T : ℕ) (ht : 0 < T)
    (orbit : V → Prop) (self : orbit v)
    (level : V → I → ℕ) (h0 : ∀ i, level v i = 0)
    (recv : (r v).2 = L.targetU (r v).1) (split : ∀ i, l i + view i = r i) :
    let weight := fun i => if orbit i then Kernel.K J T (level i) else 0
    L.mixed r y weight v -
      (∑ q ∈ hits v (L.matchKey r y weight l view v), L.charge r y weight q) =
      L.answer (r v).1 (y v) := by
  intro weight
  refine L.correct r y weight l view v ?_ recv split
  have hz : level v = fun _ => 0 := funext h0
  dsimp only [weight]
  rw [if_pos self,hz,Kernel.origin J ht]

end Face.Rows.Table
