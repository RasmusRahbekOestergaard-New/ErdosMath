import Mathlib
import Definitions.Def_E5_Covering

open Finset
open Erdos5
open Classical
theorem solution (T : Finset ℕ) (hT : ∀ p ∈ T, 0 < p) (R : Finset ℕ) :
    ∃ a : ℕ → ℕ, ((R.filter fun m => ∀ p ∈ T, ¬ m ≡ a p [MOD p]).card : ℝ) ≤
      R.card * ∏ p ∈ T, (1 - 1 / (p : ℝ)) := by
  classical
  induction T using Finset.induction_on with
  | empty => exact ⟨fun _ => 0, by simp⟩
  | insert p T hpT ih =>
    obtain ⟨a, ha⟩ := ih fun q hq => hT q (mem_insert_of_mem hq)
    have hp : 0 < p := hT p (mem_insert_self _ _)
    set R' := R.filter fun m => ∀ q ∈ T, ¬ m ≡ a q [MOD q] with hR'
    -- pigeonhole: some class mod `p` contains at least `|R'| / p` elements of `R'`
    obtain ⟨r, hr⟩ : ∃ r, R'.card ≤ p * (R'.filter fun m => m % p = r).card := by
      by_contra hcon
      push Not at hcon
      have hsum : R'.card = ∑ r ∈ range p, (R'.filter fun m => m % p = r).card :=
        card_eq_sum_card_fiberwise fun m _ => mem_range.2 (Nat.mod_lt _ hp)
      have : ∑ r ∈ range p, p * (R'.filter fun m => m % p = r).card
          < ∑ _r ∈ range p, R'.card :=
        sum_lt_sum_of_nonempty (nonempty_range_iff.2 hp.ne') fun r _ => hcon r
      rw [← mul_sum, ← hsum, sum_const, card_range, smul_eq_mul] at this
      exact lt_irrefl _ this
    refine ⟨Function.update a p r, ?_⟩
    have hset : (R.filter fun m => ∀ q ∈ insert p T, ¬ m ≡ Function.update a p r q [MOD q])
        = R' \ (R'.filter fun m => m % p = r) := by
      ext m
      simp only [mem_filter, mem_sdiff, hR', forall_mem_insert, Function.update_self, not_and]
      have h1 : (∀ q ∈ T, ¬ m ≡ Function.update a p r q [MOD q]) ↔
          ∀ q ∈ T, ¬ m ≡ a q [MOD q] := by
        refine forall₂_congr fun q hq => ?_
        rw [Function.update_of_ne (fun h : q = p => hpT (h ▸ hq))]
      have h2 : m ≡ r [MOD p] ↔ m % p = r % p := Iff.rfl
      constructor
      · rintro ⟨hm, hmp, hmT⟩
        refine ⟨⟨hm, h1.1 hmT⟩, fun _ hmr => hmp ?_⟩
        rw [h2, ← hmr, Nat.mod_mod]
      · rintro ⟨⟨hm, hmT⟩, hmr⟩
        by_cases hrp : r < p
        · refine ⟨hm, fun hmp => hmr ⟨hm, hmT⟩ ?_, h1.2 hmT⟩
          rw [h2, Nat.mod_eq_of_lt hrp] at hmp
          exact hmp
        · -- then the fibre is empty, so `R'` is empty
          have : (R'.filter fun m => m % p = r).card = 0 := by
            rw [card_eq_zero, filter_eq_empty_iff]
            intro x _ hx
            exact hrp (hx ▸ Nat.mod_lt _ hp)
          rw [this, mul_zero, Nat.le_zero, card_eq_zero] at hr
          have : m ∈ R' := by rw [hR']; exact mem_filter.2 ⟨hm, hmT⟩
          rw [hr] at this
          exact absurd this (notMem_empty _)
    rw [hset, card_sdiff_of_subset (filter_subset _ _), prod_insert hpT,
      Nat.cast_sub (card_le_card (filter_subset _ _))]
    have hp' : (0 : ℝ) < p := by exact_mod_cast hp
    have hr' : (R'.card : ℝ) ≤ p * (R'.filter fun m => m % p = r).card := by exact_mod_cast hr
    have h3 : (R'.card : ℝ) / p ≤ (R'.filter fun m => m % p = r).card := by
      rw [div_le_iff₀ hp']; linarith
    have h4 : 0 ≤ 1 - 1 / (p : ℝ) := by
      rw [sub_nonneg, div_le_one hp']; exact_mod_cast hp
    calc (R'.card : ℝ) - (R'.filter fun m => m % p = r).card
        ≤ R'.card - R'.card / p := by linarith
      _ = R'.card * (1 - 1 / (p : ℝ)) := by ring
      _ ≤ (R.card * ∏ q ∈ T, (1 - 1 / (q : ℝ))) * (1 - 1 / (p : ℝ)) :=
          mul_le_mul_of_nonneg_right ha h4
      _ = _ := by ring
