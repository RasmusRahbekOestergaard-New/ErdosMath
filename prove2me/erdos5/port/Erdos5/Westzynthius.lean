import Erdos5.Defs
import Erdos5.Covering

/-!
# Westzynthius' theorem: `∞` is a limit point of the normalised prime gaps

For every `A` there are infinitely many `n` with `p (n+1) - p n ≥ A log n` (Westzynthius 1931).
The proof is the Erdős–Rankin covering construction of `Erdos5.Covering`, fed with Chebyshev's
bounds for `π` from Mathlib (`Chebyshev.eventually_primeCounting_le`, `Chebyshev.psi_ge`), the
divergence of `∑ 1/p` (`not_summable_one_div_on_primes`) and `primorial_le_four_pow`.
It does not use the prime number theorem.
-/

open Finset Filter Real
open scoped Topology

namespace Erdos5

/-! ### From a run of composites to a prime gap -/

/-- If `N ≥ 2` and `N + 1, …, N + U` are all composite, then the gap after the last prime
`≤ N`, whose index is `n = π(N) - 1`, is larger than `U`. -/
theorem exists_primeGap_gt (N U : ℕ) (hN : 2 ≤ N) (h : ∀ m ∈ Icc 1 U, ¬ (N + m).Prime) :
    ∃ n, n + 1 = Nat.primeCounting N ∧ n ≤ N ∧ U < primeGap n := by
  have hinf := Nat.infinite_setOfPred_prime
  have hk : 0 < Nat.count Nat.Prime (N + 1) := by
    rw [Nat.lt_nth_iff_count_lt hinf, Nat.nth_prime_zero_eq_two]; omega
  obtain ⟨n, hn⟩ : ∃ n, n + 1 = Nat.count Nat.Prime (N + 1) := ⟨_, Nat.sub_add_cancel hk⟩
  have h1 : Nat.nth Nat.Prime n < N + 1 := Nat.nth_lt_of_lt_count (by omega)
  have h2 : N + U < Nat.nth Nat.Prime (n + 1) := by
    by_contra hcon
    push Not at hcon
    have hprime : (Nat.nth Nat.Prime (n + 1)).Prime := Nat.prime_nth_prime _
    by_cases hle : Nat.nth Nat.Prime (n + 1) < N + 1
    · have hlt : n + 1 < Nat.count Nat.Prime (N + 1) := (Nat.lt_nth_iff_count_lt hinf).2 hle
      omega
    · refine h (Nat.nth Nat.Prime (n + 1) - N) (mem_Icc.2 ⟨by omega, by omega⟩) ?_
      rwa [Nat.add_sub_cancel' (by omega)]
  refine ⟨n, hn, ?_, ?_⟩
  · have hid : n ≤ Nat.nth Nat.Prime n := (Nat.nth_strictMono hinf).id_le n
    omega
  · unfold primeGap
    omega

/-! ### Analytic input -/

/-- `∏_{p ≤ z} (1 - 1/p)` is arbitrarily small, because `∑ 1/p` diverges. -/
theorem exists_prod_primesBelow_le {ε : ℝ} (hε : 0 < ε) :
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

/-- Chebyshev's upper bound `π(n) ≤ 2 n / log n` for large `n`. -/
theorem eventually_primeCounting_le_two :
    ∀ᶠ n : ℕ in atTop, (Nat.primeCounting n : ℝ) ≤ 2 * n / log n := by
  have h := (tendsto_natCast_atTop_atTop (R := ℝ)).eventually
    (Chebyshev.eventually_primeCounting_le (ε := 1 / 2) (by norm_num))
  filter_upwards [h, eventually_ge_atTop 2] with n hn hn2
  rw [Nat.floor_natCast] at hn
  have hlog4 : log 4 ≤ 3 / 2 := by
    have : log 4 = 2 * log 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, log_pow]; norm_num
    have := log_two_lt_d9
    linarith
  have hlogn : 0 < log (n : ℝ) := log_pos (by exact_mod_cast hn2)
  refine hn.trans ?_
  gcongr
  linarith

/-- Chebyshev's lower bound `π(n) ≥ n / (2 log n)` for large `n`. -/
theorem eventually_le_primeCounting :
    ∀ᶠ n : ℕ in atTop, (n : ℝ) / (2 * log n) ≤ Nat.primeCounting n := by
  filter_upwards [eventually_ge_atTop 200] with n hn
  have hn' : (200 : ℝ) ≤ n := by exact_mod_cast hn
  have hlogn : 0 < log (n : ℝ) := log_pos (by linarith)
  have h1 := Chebyshev.psi_ge n
  have h2 := Chebyshev.psi_le_primeCounting_mul_log n
  have hlog2 := log_two_gt_d9
  -- `log (n + 1) ≤ 2 √(n + 1) ≤ 0.18 n`
  have h3 : log ((n : ℝ) + 1) ≤ 0.18 * n := by
    have hs : 0 < √((n : ℝ) + 1) := sqrt_pos.2 (by linarith)
    have h4 : log ((n : ℝ) + 1) = 2 * log (√((n : ℝ) + 1)) := by
      rw [log_sqrt (by linarith)]; ring
    have h5 := log_le_sub_one_of_pos hs
    have h6 : √((n : ℝ) + 1) ≤ 0.09 * n := by
      rw [sqrt_le_left (by linarith)]
      nlinarith
    linarith
  rw [div_le_iff₀ (by linarith)]
  nlinarith

/-- The number of primes in `(y, w]` is `π(w) - π(y)`. -/
theorem card_primes_Ioc (y w : ℕ) (hyw : y ≤ w) :
    ((Ioc y w).filter Nat.Prime).card = Nat.primeCounting w - Nat.primeCounting y := by
  have hw : Nat.primeCounting w = ((range (w + 1)).filter Nat.Prime).card :=
    Nat.count_eq_card_filter_range _ _
  have hy : Nat.primeCounting y = ((range (y + 1)).filter Nat.Prime).card :=
    Nat.count_eq_card_filter_range _ _
  have hunion : (range (w + 1)).filter Nat.Prime =
      (range (y + 1)).filter Nat.Prime ∪ (Ioc y w).filter Nat.Prime := by
    ext p
    simp only [mem_filter, mem_range, mem_union, mem_Ioc]
    constructor
    · rintro ⟨h1, h2⟩
      by_cases h : p < y + 1
      · exact Or.inl ⟨h, h2⟩
      · exact Or.inr ⟨⟨by omega, by omega⟩, h2⟩
    · rintro (⟨h1, h2⟩ | ⟨⟨h1, h3⟩, h2⟩)
      · exact ⟨by omega, h2⟩
      · exact ⟨by omega, h2⟩
  have hdisj : Disjoint ((range (y + 1)).filter Nat.Prime) ((Ioc y w).filter Nat.Prime) := by
    rw [disjoint_left]
    intro p hp hp'
    simp only [mem_filter, mem_range, mem_Ioc] at hp hp'
    omega
  rw [hw, hy, hunion, card_union_of_disjoint hdisj]
  omega

/-- `K √y log y ≤ y` for large `y`. -/
theorem eventually_sqrt_mul_log_le (K : ℝ) :
    ∀ᶠ y : ℕ in atTop, K * √(y : ℝ) * log y ≤ y := by
  have hK : (0 : ℝ) < 1 / (|K| + 1) := by positivity
  have h := (tendsto_natCast_atTop_atTop (R := ℝ)).eventually
    ((isLittleO_log_rpow_atTop (r := 1 / 2) (by norm_num)).bound hK)
  filter_upwards [h, eventually_ge_atTop 1] with y hy hy1
  have hy1' : (1 : ℝ) ≤ y := by exact_mod_cast hy1
  have hlog : 0 ≤ log (y : ℝ) := log_nonneg hy1'
  rw [← sqrt_eq_rpow, norm_of_nonneg hlog, norm_of_nonneg (sqrt_nonneg _)] at hy
  have hs : 0 ≤ √(y : ℝ) := sqrt_nonneg _
  have hss : √(y : ℝ) * √(y : ℝ) = y := mul_self_sqrt (by linarith)
  have h1 : (|K| + 1) * log (y : ℝ) ≤ √(y : ℝ) := by
    rw [one_div, inv_mul_eq_div, le_div_iff₀ (by positivity)] at hy
    linarith
  have h2 : K * log (y : ℝ) ≤ √(y : ℝ) := by
    have : K ≤ |K| + 1 := by linarith [le_abs_self K]
    nlinarith
  nlinarith

/-! ### The theorem -/

/-- For every `C ≥ 1` there are infinitely many `n` with
`p (n+1) - p n ≥ (C / 64) log n`. -/
theorem frequently_large_gap (C : ℕ) (hC : 1 ≤ C) :
    ∃ᶠ n : ℕ in atTop, (C : ℝ) * log n ≤ 64 * primeGap n := by
  rw [frequently_atTop]
  intro n₀
  have hC' : (1 : ℝ) ≤ C := by exact_mod_cast hC
  obtain ⟨z, hz⟩ := exists_prod_primesBelow_le (ε := 1 / (2 * (C : ℝ) ^ 2)) (by positivity)
  set δ := ∏ p ∈ (z + 1).primesBelow, (1 - 1 / (p : ℝ)) with hδdef
  have hδ0 : 0 ≤ δ := prod_nonneg fun p hp => by
    have : (1 : ℝ) ≤ p := by exact_mod_cast (Nat.prime_of_mem_primesBelow hp).pos
    rw [sub_nonneg, div_le_one (by linarith)]; exact this
  set K : ℝ := 2 ^ (z + 1).primesBelow.card * √(C : ℝ) with hK
  have htC : Tendsto (fun y : ℕ => C * y) atTop atTop :=
    tendsto_atTop_mono (fun y => Nat.le_mul_of_pos_left y hC) tendsto_id
  have ht16 : Tendsto (fun y : ℕ => 16 * y) atTop atTop :=
    tendsto_atTop_mono (fun y => Nat.le_mul_of_pos_left y (by norm_num)) tendsto_id
  obtain ⟨y, h1, h2, h3, h4, h5, h6, h7⟩ :=
    (((htC.eventually eventually_primeCounting_le_two).and <|
      eventually_primeCounting_le_two.and <|
      (ht16.eventually eventually_le_primeCounting).and <|
      (eventually_sqrt_mul_log_le K).and <|
      (eventually_ge_atTop 16).and <|
      (eventually_ge_atTop z).and <|
      Nat.tendsto_primeCounting.eventually_ge_atTop (n₀ + 1))).exists
  have hy16 : (16 : ℝ) ≤ y := by exact_mod_cast h5
  have hy0 : (0 : ℝ) < y := by linarith
  have hℓ : 0 < log (y : ℝ) := log_pos (by linarith)
  -- the counting hypothesis of the covering lemma
  have hA : ((2 ^ (z + 1).primesBelow.card * (C * y).sqrt : ℕ) : ℝ) ≤ y / log y := by
    rw [le_div_iff₀ hℓ]
    have hsq : ((C * y).sqrt : ℝ) ≤ √(C : ℝ) * √(y : ℝ) := by
      rw [← sqrt_mul (by positivity)]
      exact_mod_cast nat_sqrt_le_real_sqrt
    have : (2 : ℝ) ^ (z + 1).primesBelow.card * ((C * y).sqrt : ℝ) ≤ K * √(y : ℝ) := by
      rw [hK, mul_assoc]; gcongr
    push_cast
    calc (2 : ℝ) ^ (z + 1).primesBelow.card * ((C * y).sqrt : ℝ) * log y
        ≤ K * √(y : ℝ) * log y := by gcongr
      _ ≤ y := h4
  have hB : ((C * Nat.primeCounting (C * y) : ℕ) : ℝ) ≤ 2 * (C : ℝ) ^ 2 * (y / log y) := by
    push_cast at h1 ⊢
    have hlog : log (y : ℝ) ≤ log ((C : ℝ) * y) := log_le_log hy0 (by nlinarith)
    have : (Nat.primeCounting (C * y) : ℝ) ≤ 2 * (C * y) / log y :=
      h1.trans (by gcongr)
    calc (C : ℝ) * Nat.primeCounting (C * y) ≤ C * (2 * (C * y) / log y) := by gcongr
      _ = 2 * (C : ℝ) ^ 2 * (y / log y) := by ring
  have hyℓ : 0 ≤ (y : ℝ) / log y := by positivity
  have hL : 2 * ((y : ℝ) / log y) ≤ ((Ioc y (16 * y)).filter Nat.Prime).card := by
    rw [card_primes_Ioc y (16 * y) (by omega),
      Nat.cast_sub (Nat.monotone_primeCounting (by omega))]
    push_cast at h3
    have hlog16 : log (16 * (y : ℝ)) ≤ 2 * log y := by
      rw [log_mul (by norm_num) hy0.ne']
      linarith [log_le_log (by norm_num : (0 : ℝ) < 16) hy16]
    have h8 : 4 * ((y : ℝ) / log y) ≤ Nat.primeCounting (16 * y) := by
      refine le_trans ?_ h3
      have hlog16pos : 0 < log (16 * (y : ℝ)) := log_pos (by linarith)
      rw [le_div_iff₀ (by linarith)]
      have hcancel : (y : ℝ) / log y * log y = y := div_mul_cancel₀ _ hℓ.ne'
      nlinarith [mul_le_mul_of_nonneg_left hlog16 hyℓ]
    have h9 : (Nat.primeCounting y : ℝ) ≤ 2 * ((y : ℝ) / log y) := by
      rw [← mul_div_assoc]; exact h2
    linarith
  have hcount : ((2 ^ (z + 1).primesBelow.card * (C * y).sqrt +
      C * Nat.primeCounting (C * y) : ℕ) : ℝ) * δ ≤ ((Ioc y (16 * y)).filter Nat.Prime).card := by
    rw [Nat.cast_add]
    have hsum : ((2 ^ (z + 1).primesBelow.card * (C * y).sqrt : ℕ) : ℝ) +
        ((C * Nat.primeCounting (C * y) : ℕ) : ℝ) ≤ 3 * (C : ℝ) ^ 2 * (y / log y) := by
      have : (y : ℝ) / log y ≤ (C : ℝ) ^ 2 * (y / log y) :=
        le_mul_of_one_le_left hyℓ (by nlinarith)
      linarith
    calc _ ≤ 3 * (C : ℝ) ^ 2 * (y / log y) * (1 / (2 * (C : ℝ) ^ 2)) :=
          mul_le_mul hsum hz hδ0 (by positivity)
      _ = 3 / 2 * ((y : ℝ) / log y) := by field_simp
      _ ≤ 2 * ((y : ℝ) / log y) := by linarith
      _ ≤ _ := hL
  obtain ⟨a, ha⟩ := exists_cover C z y (16 * y) h6 (by omega) hcount
  obtain ⟨N, hN1, hN2, hN3⟩ := exists_composite_run a (16 * y) (C * y) ha
  obtain ⟨n, hn1, hn2, hn3⟩ := exists_primeGap_gt N (C * y) (by omega) hN3
  refine ⟨n, ?_, ?_⟩
  · have : Nat.primeCounting y ≤ Nat.primeCounting N := Nat.monotone_primeCounting (by omega)
    omega
  · have hgap : (C : ℝ) * y ≤ primeGap n := by exact_mod_cast hn3.le
    have hlogn : log (n : ℝ) ≤ 64 * y := by
      rcases Nat.eq_zero_or_pos n with rfl | hn0
      · simp
      have hNle : (N : ℝ) ≤ (16 * (y : ℝ) + 1) * 4 ^ (16 * y) := by
        have := hN2.trans (Nat.mul_le_mul_left _ (primorial_le_four_pow (16 * y)))
        exact_mod_cast this
      have hn0' : (0 : ℝ) < n := by exact_mod_cast hn0
      have hnN : (n : ℝ) ≤ N := by exact_mod_cast hn2
      calc log (n : ℝ) ≤ log ((16 * (y : ℝ) + 1) * 4 ^ (16 * y)) :=
            log_le_log hn0' (hnN.trans hNle)
        _ = log (16 * (y : ℝ) + 1) + (16 * y : ℕ) * log 4 := by
            rw [log_mul (by positivity) (by positivity), log_pow]
        _ ≤ 16 * y + (16 * y : ℕ) * 3 := by
            have h10 := log_le_sub_one_of_pos (by positivity : (0 : ℝ) < 16 * (y : ℝ) + 1)
            have h11 := log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 4)
            have : (0 : ℝ) ≤ ((16 * y : ℕ) : ℝ) := by positivity
            nlinarith
        _ = 64 * y := by push_cast; ring
    nlinarith

/-- **Westzynthius (1931).** For every `A` there are infinitely many `n` with
`(p (n+1) - p n) / log n ≥ A`. -/
theorem frequently_le_normalizedGap (A : ℝ) : ∃ᶠ n in atTop, A ≤ normalizedGap n := by
  set C := max 1 ⌈64 * A⌉₊ with hC
  have h := (frequently_large_gap C (le_max_left _ _)).and_eventually (eventually_ge_atTop 2)
  refine h.mono fun n ⟨hn, hn2⟩ => ?_
  have hlog : 0 < log (n : ℝ) := log_pos (by exact_mod_cast hn2)
  have hCA : 64 * A ≤ C := (Nat.le_ceil _).trans (by exact_mod_cast le_max_right _ _)
  rw [normalizedGap, le_div_iff₀ hlog]
  nlinarith

/-- **`∞ ∈ S`** (`erdos_5.variants.westzynthius` of formal-conjectures): there is a strictly
increasing sequence of indices along which the normalised prime gaps tend to infinity. -/
theorem inftyMem : InftyMem := by
  obtain ⟨φ, hφ, h⟩ := extraction_forall_of_frequently
    (P := fun i n => (i : ℝ) ≤ normalizedGap n) fun i => frequently_le_normalizedGap i
  exact ⟨φ, hφ, tendsto_atTop_mono h tendsto_natCast_atTop_atTop⟩

/-- The normalised prime gaps are unbounded. -/
theorem not_bddAbove_normalizedGap : ¬ BddAbove (Set.range normalizedGap) := by
  rintro ⟨M, hM⟩
  obtain ⟨n, hn⟩ := (frequently_le_normalizedGap (M + 1)).exists
  linarith [hM ⟨n, rfl⟩]

end Erdos5
