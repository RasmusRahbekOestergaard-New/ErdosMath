import Mathlib
import Definitions.Def_Sieve_SelbergBounds_defs
import Theorems.Thm_SelbergSieve_selberg_bound_simple
import Definitions.Def_E5_DistinctGaps
import Theorems.Thm_Erdos5_card_prime_pairs_le_explicit
import Theorems.Thm_Erdos5_card_primeGap_eq_le

open Finset Filter Real
open scoped Topology
open Erdos5
open Classical
theorem solution (x : ℕ) (hx : 2 ^ 64 ≤ x) (E : Finset ℕ) (hE : ∀ g ∈ E, 1 ≤ g)
    (T : Finset ℕ) (hT : T ⊆ gapIndices x) (hTE : ∀ n ∈ T, primeGap n ∈ E) :
    (#T : ℝ) ≤ #E * (1 + 2 * √(x : ℝ)) + 4096 * (x / log x ^ 2) *
      ∑ g ∈ E, ∏ p ∈ g.primeFactors, (1 - 1 / (p : ℝ))⁻¹ := by
  have h1 : #T = ∑ g ∈ E, #{n ∈ T | primeGap n = g} := card_eq_sum_card_fiberwise hTE
  have h2 : ∀ g ∈ E, ((#{n ∈ T | primeGap n = g} : ℕ) : ℝ) ≤
      1 + 2 * √(x : ℝ) +
        4096 * (∏ p ∈ g.primeFactors, (1 - 1 / (p : ℝ))⁻¹) * (x / log x ^ 2) := by
    intro g hg
    have hsub : {n ∈ T | primeGap n = g} ⊆ {n ∈ gapIndices x | primeGap n = g} :=
      filter_subset_filter _ hT
    have h3 := (card_le_card hsub).trans (card_primeGap_eq_le x g)
    exact le_trans (by exact_mod_cast h3) (card_prime_pairs_le_explicit x g hx (hE g hg))
  have ha : ∑ _g ∈ E, (1 + 2 * √(x : ℝ)) = #E * (1 + 2 * √(x : ℝ)) := by simp; ring
  have hb : ∑ g ∈ E,
      4096 * (∏ p ∈ g.primeFactors, (1 - 1 / (p : ℝ))⁻¹) * (x / log (x : ℝ) ^ 2) =
      4096 * (x / log (x : ℝ) ^ 2) * ∑ g ∈ E, ∏ p ∈ g.primeFactors, (1 - 1 / (p : ℝ))⁻¹ := by
    rw [mul_sum]; exact sum_congr rfl fun g _ => by ring
  calc (#T : ℝ) = ∑ g ∈ E, ((#{n ∈ T | primeGap n = g} : ℕ) : ℝ) := by
        rw [h1]; push_cast; rfl
    _ ≤ ∑ g ∈ E, (1 + 2 * √(x : ℝ) +
          4096 * (∏ p ∈ g.primeFactors, (1 - 1 / (p : ℝ))⁻¹) * (x / log x ^ 2)) :=
        sum_le_sum h2
    _ = _ := by rw [sum_add_distrib, ha, hb]
