/-
Lemma 4.1 (averaging over primes and greedy covering) and the greedy covering of Section 5.1.

* `markov_half`, `qualify_within`: if the extra counts over the true count have mean at most `E`,
  at least half the primes have extra count at most `2E`, and every prime whose count is within
  `2E` of the minimum has extra count at most `3E` (Lemma 4.1, "at least half qualify by averaging,
  and each qualifying count is within `3E` of the true count").
* `exists_good_candidate`: if every output qualifies for at least `k` of `m` candidates, some
  candidate covers at least a `k/m` fraction of any set of outputs.
* `greedy_cover_fraction`: after `j` greedy rounds at most a `(1 − k/m)ʲ` fraction remains
  uncovered (Section 5.1, "covers a fraction at least `n^{−r}` each time").
* `greedy_cover_log`: with `2k ≥ m`, `⌊log₂ #O⌋ + 1` candidates cover every output (Lemma 4.1,
  "logarithmically many primes suffice").
-/
import Mathlib

namespace MinPlusLiu

open Finset

/-- Lemma 4.1, averaging: nonnegative extra counts with mean at most `E` are at most `2E` for at
least half of the primes. -/
theorem markov_half {β : Type*} (P : Finset β) (e : β → ℝ) (E : ℝ) (he : ∀ p ∈ P, 0 ≤ e p)
    (hmean : ∑ p ∈ P, e p ≤ P.card * E) :
    P.card ≤ 2 * (P.filter (fun p => e p ≤ 2 * E)).card := by
  have hsplit := Finset.card_filter_add_card_filter_not (s := P) (fun p => e p ≤ 2 * E)
  set G := P.filter (fun p => e p ≤ 2 * E)
  set Bd := P.filter (fun p => ¬ e p ≤ 2 * E)
  -- the bad primes carry more than `2E` each
  have hbad : (Bd.card : ℝ) * (2 * E) ≤ ∑ p ∈ P, e p := by
    calc (Bd.card : ℝ) * (2 * E) = ∑ p ∈ Bd, 2 * E := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ p ∈ Bd, e p := by
          apply Finset.sum_le_sum; intro p hp
          rw [Finset.mem_filter] at hp; linarith [hp.2]
      _ ≤ ∑ p ∈ P, e p :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
            (fun p hp _ => he p hp)
  rcases lt_or_ge 0 E with hE | hE
  · have : (Bd.card : ℝ) * 2 ≤ P.card := by
      have := hbad.trans hmean
      nlinarith
    have h2 : Bd.card * 2 ≤ P.card := by exact_mod_cast this
    omega
  · -- `E ≤ 0` forces every extra count to vanish, so every prime qualifies
    have hBd : Bd = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro p hp hne
      have hsum : ∑ q ∈ P, e q ≤ 0 := by
        have : (P.card : ℝ) * E ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) hE
        linarith
      have hle : e p ≤ ∑ q ∈ P, e q :=
        Finset.single_le_sum (fun q hq => he q hq) hp
      have hnn : 0 ≤ ∑ q ∈ P, e q := Finset.sum_nonneg (fun q hq => he q hq)
      have hc : (1 : ℝ) ≤ P.card := by exact_mod_cast Finset.card_pos.mpr ⟨p, hp⟩
      have hE0 : 0 ≤ E := by nlinarith
      exact hne (by linarith)
    rw [hBd, Finset.card_empty] at hsplit
    omega

/-- Lemma 4.1: counts `T + e p` with nonnegative extras of mean at most `E`. Some prime has extra
count at most `E`, and any prime whose count is within `2E` of every count has extra at most `3E`. -/
theorem qualify_within {β : Type*} (P : Finset β) (hP : P.Nonempty) (e : β → ℝ) (T E : ℝ)
    (hmean : ∑ p ∈ P, e p ≤ P.card * E) (p : β)
    (hq : ∀ p' ∈ P, T + e p ≤ T + e p' + 2 * E) : e p ≤ 3 * E := by
  obtain ⟨p₀, hp₀, hmin⟩ := Finset.exists_min_image P e hP
  have : e p₀ ≤ E := by
    have h1 : (P.card : ℝ) * e p₀ ≤ ∑ p ∈ P, e p := by
      rw [← nsmul_eq_mul, ← Finset.sum_const]
      exact Finset.sum_le_sum (fun q hq => hmin q hq)
    have hc : (0 : ℝ) < P.card := by exact_mod_cast hP.card_pos
    nlinarith
  linarith [hq p₀ hp₀]

/-- Averaging: if every output in `U` qualifies for at least `k` of the `m = #P` candidates, some
candidate covers at least `k · #U / m` outputs of `U`. -/
theorem exists_good_candidate {α β : Type*} (U : Finset α) (P : Finset β) (hP : P.Nonempty)
    (Q : α → β → Prop) [∀ o p, Decidable (Q o p)] (k : ℕ)
    (hk : ∀ o ∈ U, k ≤ (P.filter (fun p => Q o p)).card) :
    ∃ p ∈ P, k * U.card ≤ P.card * (U.filter (fun o => Q o p)).card := by
  have hdouble : ∑ p ∈ P, (U.filter (fun o => Q o p)).card
      = ∑ o ∈ U, (P.filter (fun p => Q o p)).card := by
    simp only [Finset.card_filter]
    exact Finset.sum_comm
  have hlow : k * U.card ≤ ∑ p ∈ P, (U.filter (fun o => Q o p)).card := by
    rw [hdouble, mul_comm, ← smul_eq_mul, ← Finset.sum_const]
    exact Finset.sum_le_sum hk
  obtain ⟨p, hp, hmax⟩ := Finset.exists_max_image P (fun p => (U.filter (fun o => Q o p)).card) hP
  refine ⟨p, hp, hlow.trans ?_⟩
  calc ∑ p ∈ P, (U.filter (fun o => Q o p)).card
      ≤ ∑ _p ∈ P, (U.filter (fun o => Q o p)).card := Finset.sum_le_sum hmax
    _ = P.card * (U.filter (fun o => Q o p)).card := by rw [Finset.sum_const, smul_eq_mul]

/-- Section 5.1 / Lemma 4.1, greedy covering: if every output qualifies for at least `k` of the
`m = #P` candidates, then for every `j` some `j` candidates leave uncovered at most a
`((m − k)/m)ʲ` fraction of the outputs. -/
theorem greedy_cover_fraction {α β : Type*} [DecidableEq α] [DecidableEq β] (O : Finset α)
    (P : Finset β) (hP : P.Nonempty) (Q : α → β → Prop) [∀ o p, Decidable (Q o p)] (k : ℕ)
    (hk : ∀ o ∈ O, k ≤ (P.filter (fun p => Q o p)).card) :
    ∀ j : ℕ, ∃ S ⊆ P, S.card ≤ j ∧
      P.card ^ j * (O.filter (fun o => ∀ p ∈ S, ¬ Q o p)).card ≤ (P.card - k) ^ j * O.card := by
  intro j
  induction j with
  | zero => exact ⟨∅, Finset.empty_subset _, le_rfl, by simp⟩
  | succ j ih =>
    obtain ⟨S, hSP, hSc, hS⟩ := ih
    set U := O.filter (fun o => ∀ p ∈ S, ¬ Q o p)
    obtain ⟨p, hp, hcov⟩ := exists_good_candidate U P hP Q k
      (fun o ho => hk o (Finset.mem_filter.mp ho).1)
    refine ⟨insert p S, Finset.insert_subset hp hSP,
      (Finset.card_insert_le _ _).trans (by omega), ?_⟩
    have hU' : O.filter (fun o => ∀ q ∈ insert p S, ¬ Q o q) = U.filter (fun o => ¬ Q o p) := by
      ext o
      simp only [U, Finset.mem_filter, Finset.forall_mem_insert]
      tauto
    rw [hU']
    have hsplit := Finset.card_filter_add_card_filter_not (s := U) (fun o => Q o p)
    -- `m · #(U \ covered) ≤ (m − k) · #U`
    have hstep : P.card * (U.filter (fun o => ¬ Q o p)).card ≤ (P.card - k) * U.card := by
      rcases Finset.eq_empty_or_nonempty U with hU | ⟨o, ho⟩
      · rw [hU]; simp
      · have hkm : k ≤ P.card :=
          (hk o (Finset.mem_filter.mp ho).1).trans (Finset.card_filter_le _ _)
        have hm : P.card * (U.filter (fun o => Q o p)).card
            + P.card * (U.filter (fun o => ¬ Q o p)).card = P.card * U.card := by
          rw [← Nat.mul_add, hsplit]
        zify [hkm] at hcov hm ⊢
        nlinarith
    calc P.card ^ (j + 1) * (U.filter (fun o => ¬ Q o p)).card
        = P.card ^ j * (P.card * (U.filter (fun o => ¬ Q o p)).card) := by ring
      _ ≤ P.card ^ j * ((P.card - k) * U.card) := Nat.mul_le_mul_left _ hstep
      _ = (P.card - k) * (P.card ^ j * U.card) := by ring
      _ ≤ (P.card - k) * ((P.card - k) ^ j * O.card) := Nat.mul_le_mul_left _ hS
      _ = (P.card - k) ^ (j + 1) * O.card := by ring

/-- Lemma 4.1, "greedily select a prime covering at least half the still uncovered outputs;
logarithmically many primes suffice": if every output qualifies for at least half of the
candidates, `⌊log₂ #O⌋ + 1` candidates cover every output. -/
theorem greedy_cover_log {α β : Type*} [DecidableEq α] [DecidableEq β] (O : Finset α)
    (P : Finset β) (hP : P.Nonempty) (Q : α → β → Prop) [∀ o p, Decidable (Q o p)] (k : ℕ)
    (hhalf : P.card ≤ 2 * k) (hk : ∀ o ∈ O, k ≤ (P.filter (fun p => Q o p)).card) :
    ∃ S ⊆ P, S.card ≤ Nat.log 2 O.card + 1 ∧ ∀ o ∈ O, ∃ p ∈ S, Q o p := by
  set j := Nat.log 2 O.card + 1
  obtain ⟨S, hSP, hSc, hS⟩ := greedy_cover_fraction O P hP Q k hk j
  refine ⟨S, hSP, hSc, ?_⟩
  set u := (O.filter (fun o => ∀ p ∈ S, ¬ Q o p)).card
  have hm : 0 < P.card ^ j := pow_pos hP.card_pos j
  have h2 : 2 ^ j * (P.card - k) ^ j ≤ P.card ^ j := by
    rw [← mul_pow]; exact Nat.pow_le_pow_left (by omega) j
  have h3 : P.card ^ j * (2 ^ j * u) ≤ P.card ^ j * O.card := by
    calc P.card ^ j * (2 ^ j * u) = 2 ^ j * (P.card ^ j * u) := by ring
      _ ≤ 2 ^ j * ((P.card - k) ^ j * O.card) := Nat.mul_le_mul_left _ hS
      _ = (2 ^ j * (P.card - k) ^ j) * O.card := by ring
      _ ≤ P.card ^ j * O.card := Nat.mul_le_mul_right _ h2
  have h4 : 2 ^ j * u ≤ O.card := Nat.le_of_mul_le_mul_left h3 hm
  have h5 : O.card < 2 ^ j := Nat.lt_pow_succ_log_self (by norm_num) _
  have hu : u = 0 := by
    by_contra hne
    have : 2 ^ j ≤ 2 ^ j * u := Nat.le_mul_of_pos_right _ (Nat.pos_of_ne_zero hne)
    omega
  intro o ho
  by_contra hno
  push Not at hno
  have : o ∈ O.filter (fun o => ∀ p ∈ S, ¬ Q o p) := Finset.mem_filter.mpr ⟨ho, hno⟩
  have := Finset.card_pos.mpr ⟨o, this⟩
  omega

end MinPlusLiu
