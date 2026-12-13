import Mathlib
import Definitions.Def_HL_Theorem
import Theorems.Thm_HollandLeinhardt_covariance_H_grouped
import Theorems.Thm_HollandLeinhardt_card_mul_pbarj_self_ne
import Theorems.Thm_HollandLeinhardt_choose_sq_eq

open Finset MeasureTheory ProbabilityTheory
open HollandLeinhardt
variable {V : Type*} [Fintype V] [DecidableEq V]
variable {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
variable {ι : Type*} (k : ℕ) (cls : Ω → Finset V → ι)
theorem solution [IsProbabilityMeasure μ] (hcls : ∀ K u, MeasurableSet {ω | cls ω K = u})
    {u v : ι} (huv : u ≠ v) :
    cov[H k cls u, H k cls v; μ] = (Fintype.card V).choose k *
      (-(pbar μ k cls u * pbar μ k cls v) +
        ∑ j ∈ range k, ((Fintype.card V - k).choose (k - j) * k.choose j : ℝ) *
          (pbarj μ k cls j u v - pbar μ k cls u * pbar μ k cls v)) := by
  rw [covariance_H_grouped μ k cls hcls,
    show ∀ a b c : ℝ, a * b * (a * c) = a * (b * c) * a from fun a b c => by ring,
    choose_sq_eq, sum_range_succ, sum_range_succ, card_mul_pbarj_self_ne μ k cls huv]
  simp only [Nat.sub_self, Nat.choose_zero_right, Nat.choose_self, Nat.cast_one, mul_one]
  rw [mul_add, mul_sum]
  have : ∀ j ∈ range k, ((Fintype.card V).choose k * (Fintype.card V - k).choose (k - j) *
      k.choose j : ℝ) * pbarj μ k cls j u v - ((Fintype.card V).choose k *
        (Fintype.card V - k).choose (k - j) * k.choose j : ℝ) *
          (pbar μ k cls u * pbar μ k cls v) =
      (Fintype.card V).choose k * (((Fintype.card V - k).choose (k - j) * k.choose j : ℝ) *
        (pbarj μ k cls j u v - pbar μ k cls u * pbar μ k cls v)) := fun j _ => by ring
  rw [← sum_congr rfl this, sum_sub_distrib]
  ring
