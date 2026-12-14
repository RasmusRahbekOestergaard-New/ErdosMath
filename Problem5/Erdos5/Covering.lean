import Mathlib

/-!
# Covering an interval by residue classes of small primes

The combinatorial heart of Westzynthius' theorem, in the simple form of the Erdős–Rankin
construction: if `C` is fixed and `y` is large, one can choose a residue class `a p (mod p)` for
every prime `p ≤ 16 y` such that every integer of `[1, C y]` lies in one of the classes.

* primes `z < p ≤ y` take the class `0`; what survives is either `z`-smooth or of the form
  `k q` with `q > y` prime and `k < C`;
* primes `p ≤ z` take classes greedily, each removing at least a proportion `1/p` of what is
  left, so that the survivors shrink by the factor `∏_{p ≤ z} (1 - 1/p)`, which is as small as
  we like because `∑ 1/p` diverges;
* each of the few remaining integers is given its own prime in `(y, 16 y]`.
-/

open Finset

namespace Erdos5

/-- Greedy choice of residue classes: for any finite set `T` of positive moduli and any finite
set `R` of integers there are classes `a p (mod p)`, `p ∈ T`, such that the number of elements
of `R` in none of the classes is at most `|R| ∏_{p ∈ T} (1 - 1/p)`. -/
theorem exists_residues_card_le (T : Finset ℕ) (hT : ∀ p ∈ T, 0 < p) (R : Finset ℕ) :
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
      push_neg at hcon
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
        rw [Function.update_of_ne (fun h => hpT (h ▸ hq))]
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

/-- If `R` has at most as many elements as `L`, each element of `R` can be given its own
element of `L`. -/
theorem exists_assignment (R L : Finset ℕ) (h : R.card ≤ L.card) :
    ∃ a : ℕ → ℕ, ∀ m ∈ R, ∃ p ∈ L, a p = m := by
  classical
  obtain ⟨f, hfL, hfinj⟩ : ∃ f : ℕ → ℕ, (∀ m ∈ R, f m ∈ L) ∧ Set.InjOn f R := by
    have : Fintype.card R ≤ Fintype.card L := by simpa using h
    obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le this
    refine ⟨fun m => if hm : m ∈ R then (e ⟨m, hm⟩ : ℕ) else 0, fun m hm => ?_, ?_⟩
    · simp [hm]
    · intro m hm m' hm' hmm
      simp only [coe_mem, dif_pos (mem_coe.1 hm), dif_pos (mem_coe.1 hm')] at hmm
      simpa using e.injective (Subtype.ext hmm)
  refine ⟨fun p => if h : ∃ m ∈ R, f m = p then h.choose else 0, fun m hm => ⟨f m, hfL m hm, ?_⟩⟩
  have hex : ∃ m' ∈ R, f m' = f m := ⟨m, hm, rfl⟩
  simp only [dif_pos hex]
  exact hfinj (mem_coe.2 hex.choose_spec.1) (mem_coe.2 hm) hex.choose_spec.2

end Erdos5
