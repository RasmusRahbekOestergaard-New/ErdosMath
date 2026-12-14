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

open Classical in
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

/-- Instance-free form of `exists_residues_card_le`: the uncovered elements form a subset `R'`
of `R` of size at most `|R| ∏_{p ∈ T} (1 - 1/p)`. -/
theorem exists_residues_subset (T : Finset ℕ) (hT : ∀ p ∈ T, 0 < p) (R : Finset ℕ) :
    ∃ (a : ℕ → ℕ) (R' : Finset ℕ), (∀ m ∈ R, m ∉ R' → ∃ p ∈ T, m ≡ a p [MOD p]) ∧
      (R'.card : ℝ) ≤ R.card * ∏ p ∈ T, (1 - 1 / (p : ℝ)) := by
  obtain ⟨a, ha⟩ := exists_residues_card_le T hT R
  refine ⟨a, _, fun m hm hm' => ?_, ha⟩
  by_contra hcon
  push Not at hcon
  exact hm' (mem_filter.2 ⟨hm, hcon⟩)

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
      simp only [dif_pos (mem_coe.1 hm), dif_pos (mem_coe.1 hm')] at hmm
      simpa using e.injective (Subtype.ext hmm)
  refine ⟨fun p => if h : ∃ m ∈ R, f m = p then h.choose else 0, fun m hm => ⟨f m, hfL m hm, ?_⟩⟩
  have hex : ∃ m' ∈ R, f m' = f m := ⟨m, hm, rfl⟩
  simp only [dif_pos hex]
  exact hfinj (mem_coe.2 hex.choose_spec.1) (mem_coe.2 hm) hex.choose_spec.2

end Erdos5

namespace Erdos5

open Classical in
/-- The integers of `[1, U]` with no prime factor in `(z, y]`. -/
noncomputable def unsifted (U z y : ℕ) : Finset ℕ :=
  (Icc 1 U).filter fun m => ∀ p, p.Prime → z < p → p ≤ y → ¬ p ∣ m

/-- An integer of `[1, C y]` with no prime factor in `(z, y]` is either `z`-smooth or of the
form `k q` with `k < C` and `q` prime. -/
theorem card_unsifted_le (C z y : ℕ) :
    (unsifted (C * y) z y).card ≤
      2 ^ (z + 1).primesBelow.card * (C * y).sqrt + C * Nat.primeCounting (C * y) := by
  classical
  have hsub : unsifted (C * y) z y ⊆ Nat.smoothNumbersUpTo (C * y) (z + 1) ∪
      ((range C ×ˢ (C * y + 1).primesBelow).image fun kq => kq.1 * kq.2) := by
    intro m hm
    simp only [unsifted, mem_filter, mem_Icc] at hm
    obtain ⟨⟨hm1, hmU⟩, hm⟩ := hm
    rw [mem_union]
    by_cases hsm : m ∈ Nat.smoothNumbers (z + 1)
    · exact Or.inl (by
        rw [Nat.smoothNumbersUpTo, mem_filter, mem_range]; exact ⟨by omega, hsm⟩)
    · right
      rw [Nat.mem_smoothNumbers'] at hsm
      push Not at hsm
      obtain ⟨q, hq, hqm, hzq⟩ := hsm
      have hyq : y < q := by
        by_contra h
        exact hm q hq (by omega) (by omega) hqm
      obtain ⟨k, rfl⟩ := hqm
      have hkC : k < C := by
        by_contra h
        have h1 : C * q ≤ k * q := Nat.mul_le_mul_right q (by omega)
        have h2 : C * y < C * q := Nat.mul_lt_mul_of_pos_left hyq (by
          rcases Nat.eq_zero_or_pos C with rfl | h0
          · rw [zero_mul] at hmU; omega
          · exact h0)
        rw [mul_comm q k] at hmU
        omega
      have hk : 0 < k := Nat.pos_of_ne_zero (by rintro rfl; simp at hm1)
      have hqU : q ≤ C * y := le_trans (Nat.le_mul_of_pos_right q hk) hmU
      rw [mem_image]
      refine ⟨(k, q), ?_, mul_comm _ _⟩
      rw [mem_product, mem_range, Nat.primesBelow, mem_filter, mem_range]
      exact ⟨hkC, by omega, hq⟩
  calc (unsifted (C * y) z y).card
      ≤ (Nat.smoothNumbersUpTo (C * y) (z + 1)).card +
        ((range C ×ˢ (C * y + 1).primesBelow).image fun kq => kq.1 * kq.2).card :=
        (card_le_card hsub).trans (card_union_le _ _)
    _ ≤ 2 ^ (z + 1).primesBelow.card * (C * y).sqrt + C * Nat.primeCounting (C * y) := by
        refine add_le_add (Nat.smoothNumbersUpTo_card_le _ _) (card_image_le.trans ?_)
        rw [card_product, card_range, Nat.primesBelow_card_eq_primeCounting']
        rfl

/-- **Covering lemma.** If the integers of `[1, C y]` without prime factors in `(z, y]`, thinned
by the factor `∏_{p ≤ z} (1 - 1/p)`, are at most as many as the primes of `(y, w]`, then
residue classes `a p (mod p)` for the primes `p ≤ w` can be chosen to cover `[1, C y]`. -/
theorem exists_cover (C z y w : ℕ) (hzy : z ≤ y) (hyw : y ≤ w)
    (hcount : ((2 ^ (z + 1).primesBelow.card * (C * y).sqrt + C * Nat.primeCounting (C * y) : ℕ) : ℝ)
        * ∏ p ∈ (z + 1).primesBelow, (1 - 1 / (p : ℝ)) ≤ ((Ioc y w).filter Nat.Prime).card) :
    ∃ a : ℕ → ℕ, ∀ m ∈ Icc 1 (C * y), ∃ p, p.Prime ∧ p ≤ w ∧ m ≡ a p [MOD p] := by
  classical
  have hTpos : ∀ p ∈ (z + 1).primesBelow, 0 < p := fun p hp =>
    (Nat.prime_of_mem_primesBelow hp).pos
  obtain ⟨a₁, R₂, hR₂, ha₁⟩ :=
    exists_residues_subset (z + 1).primesBelow hTpos (unsifted (C * y) z y)
  have hδ : 0 ≤ ∏ p ∈ (z + 1).primesBelow, (1 - 1 / (p : ℝ)) :=
    prod_nonneg fun p hp => by
      have : (1 : ℝ) ≤ p := by exact_mod_cast hTpos p hp
      rw [sub_nonneg, div_le_one (by linarith)]; exact this
  have hcard : R₂.card ≤ ((Ioc y w).filter Nat.Prime).card := by
    have h1 : ((unsifted (C * y) z y).card : ℝ) ≤
        ((2 ^ (z + 1).primesBelow.card * (C * y).sqrt + C * Nat.primeCounting (C * y) : ℕ) : ℝ) := by
      exact_mod_cast card_unsifted_le C z y
    have : (R₂.card : ℝ) ≤ (((Ioc y w).filter Nat.Prime).card : ℝ) :=
      ha₁.trans ((mul_le_mul_of_nonneg_right h1 hδ).trans hcount)
    exact_mod_cast this
  obtain ⟨a₃, ha₃⟩ := exists_assignment R₂ _ hcard
  refine ⟨fun p => if p ≤ z then a₁ p else if p ≤ y then 0 else a₃ p, fun m hm => ?_⟩
  by_cases h1 : ∃ p, p.Prime ∧ z < p ∧ p ≤ y ∧ p ∣ m
  · obtain ⟨p, hp, hzp, hpy, hpm⟩ := h1
    refine ⟨p, hp, hpy.trans hyw, ?_⟩
    beta_reduce
    rw [if_neg (by omega), if_pos hpy]
    exact (Nat.modEq_zero_iff_dvd).2 hpm
  · have hmR₁ : m ∈ unsifted (C * y) z y := by
      rw [unsifted, mem_filter]
      exact ⟨hm, fun p hp hzp hpy hpm => h1 ⟨p, hp, hzp, hpy, hpm⟩⟩
    by_cases h2 : ∃ p ∈ (z + 1).primesBelow, m ≡ a₁ p [MOD p]
    · obtain ⟨p, hpT, hmp⟩ := h2
      have hpz : p ≤ z := Nat.lt_succ_iff.1 (Nat.lt_of_mem_primesBelow hpT)
      refine ⟨p, Nat.prime_of_mem_primesBelow hpT, by omega, ?_⟩
      beta_reduce
      rw [if_pos hpz]
      exact hmp
    · have hmR₂ : m ∈ R₂ := by
        by_contra hcon
        exact h2 (hR₂ m hmR₁ hcon)
      obtain ⟨p, hpL, hpm⟩ := ha₃ m hmR₂
      rw [mem_filter, mem_Ioc] at hpL
      refine ⟨p, hpL.2, hpL.1.2, ?_⟩
      beta_reduce
      rw [if_neg (by omega), if_neg (by omega), hpm]

/-- From a covering of `[1, U]` by residue classes modulo the primes `p ≤ w`, the Chinese
remainder theorem gives `U` consecutive composite numbers after some `N` with
`w ≤ N ≤ (w + 1) · w#`. -/
theorem exists_composite_run (a : ℕ → ℕ) (w U : ℕ)
    (hcover : ∀ m ∈ Icc 1 U, ∃ p, p.Prime ∧ p ≤ w ∧ m ≡ a p [MOD p]) :
    ∃ N, w ≤ N ∧ N ≤ (w + 1) * primorial w ∧ ∀ m ∈ Icc 1 U, ¬ (N + m).Prime := by
  classical
  set t := (range (w + 1)).filter Nat.Prime with ht
  have hs : ∀ p ∈ t, (id p : ℕ) ≠ 0 := fun p hp => (mem_filter.1 hp).2.ne_zero
  have hpp : Set.Pairwise (t : Set ℕ) (Function.onFun Nat.Coprime id) := fun p hp q hq hpq =>
    (Nat.coprime_primes (mem_filter.1 hp).2 (mem_filter.1 hq).2).2 hpq
  set N₀ := Nat.chineseRemainderOfFinset (fun p => p - a p % p) id t hs hpp with hN₀
  have hlt : (N₀ : ℕ) < primorial w := Nat.chineseRemainderOfFinset_lt_prod _ _ hs hpp
  have hprimorial : 0 < primorial w := primorial_pos w
  refine ⟨N₀ + w * primorial w, ?_, ?_, fun m hm hprime => ?_⟩
  · exact le_trans (Nat.le_mul_of_pos_right w hprimorial) (Nat.le_add_left _ _)
  · rw [add_mul, one_mul, add_comm]; exact Nat.add_le_add_left hlt.le _
  · obtain ⟨p, hp, hpw, hmp⟩ := hcover m hm
    have hpt : p ∈ t := mem_filter.2 ⟨mem_range.2 (by omega), hp⟩
    have h1 : (N₀ : ℕ) ≡ p - a p % p [MOD p] := N₀.2 p hpt
    have hpdvd : p ∣ primorial w := dvd_prod_of_mem (fun p => p) hpt
    have h2 : (N₀ : ℕ) + w * primorial w + m ≡ (p - a p % p) + 0 + a p % p [MOD p] := by
      refine (h1.add ?_).add (hmp.trans (Nat.mod_modEq _ _).symm)
      exact (Nat.modEq_zero_iff_dvd).2 (dvd_mul_of_dvd_right hpdvd w)
    have h3 : (p - a p % p) + 0 + a p % p = p := by
      have := Nat.mod_lt (a p) hp.pos; omega
    rw [h3] at h2
    have hdvd : p ∣ (N₀ : ℕ) + w * primorial w + m :=
      (Nat.modEq_zero_iff_dvd).1 (h2.trans (Nat.modEq_zero_iff_dvd.2 dvd_rfl))
    have heq := (Nat.prime_dvd_prime_iff_eq hp hprime).1 hdvd
    have hm1 : 1 ≤ m := (mem_Icc.1 hm).1
    have : w ≤ w * primorial w := Nat.le_mul_of_pos_right w hprimorial
    omega

end Erdos5
