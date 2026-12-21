import Mathlib
import Definitions.Def_E5_Covering
import Definitions.Def_E5_Defs

open Finset Filter Real
open scoped Topology
open Erdos5
theorem solution {ε : ℝ} (hε : 0 < ε) :
    ∃ z : ℕ, ∏ p ∈ (z + 1).primesBelow, (1 - 1 / (p : ℝ)) ≤ ε := by
  have hnn : ∀ n : ℕ, 0 ≤ Set.indicator {p : ℕ | p.Prime} (fun n : ℕ => (1 : ℝ) / n) n :=
    fun n => Set.indicator_nonneg (fun _ _ => by positivity) _
  have htend := (not_summable_iff_tendsto_nat_atTop_of_nonneg hnn).1 not_summable_one_div_on_primes
  obtain ⟨k, hk⟩ := (htend.eventually_ge_atTop (-log ε)).exists
  refine ⟨k, ?_⟩
  have hmono : ∑ i ∈ range k, Set.indicator {p : ℕ | p.Prime} (fun n : ℕ => (1 : ℝ) / n) i ≤
      ∑ p ∈ (k + 1).primesBelow, 1 / (p : ℝ) := by
    rw [Nat.primesBelow, sum_filter]
    have : ∀ i, Set.indicator {p : ℕ | p.Prime} (fun n : ℕ => (1 : ℝ) / n) i =
        if i.Prime then 1 / (i : ℝ) else 0 := fun i => by
      simp [Set.indicator_apply]
    simp_rw [this]
    exact sum_le_sum_of_subset_of_nonneg (range_mono (Nat.le_succ k)) fun i _ _ => by
      split_ifs <;> positivity
  calc ∏ p ∈ (k + 1).primesBelow, (1 - 1 / (p : ℝ))
      ≤ ∏ p ∈ (k + 1).primesBelow, exp (-(1 / (p : ℝ))) := by
        refine prod_le_prod (fun p hp => ?_) fun p _ => ?_
        · have : (1 : ℝ) ≤ p := by exact_mod_cast (Nat.prime_of_mem_primesBelow hp).pos
          rw [sub_nonneg, div_le_one (by linarith)]; exact this
        · have := add_one_le_exp (-(1 / (p : ℝ))); linarith
    _ = exp (-∑ p ∈ (k + 1).primesBelow, 1 / (p : ℝ)) := by
        rw [← exp_sum, sum_neg_distrib]
    _ ≤ exp (log ε) := exp_le_exp.2 (by linarith)
    _ = ε := exp_log hε
