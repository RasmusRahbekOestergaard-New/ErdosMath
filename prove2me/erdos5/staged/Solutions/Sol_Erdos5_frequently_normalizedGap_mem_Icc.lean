import Mathlib
import Definitions.Def_Sieve_SelbergBounds_defs
import Theorems.Thm_SelbergSieve_selberg_bound_simple
import Definitions.Def_E5_Covering
import Definitions.Def_E5_Defs
import Definitions.Def_E5_TwinSieve
import Theorems.Thm_Erdos5_sum_prod_primeFactors_inv_le
import Theorems.Thm_Erdos5_eventually_le_primeCounting
import Theorems.Thm_Erdos5_card_prime_pairs_le_explicit
import Theorems.Thm_Erdos5_card_primeGap_eq_le
import Theorems.Thm_Erdos5_sum_primeGap_le
import Theorems.Thm_Erdos5_eventually_sqrt_mul_log_sq_le

open Finset Filter Real
open scoped Topology
open Erdos5
set_option maxHeartbeats 1000000 in
theorem solution :
    ∃ᶠ n in atTop, normalizedGap n ∈ Set.Icc (1 / 98304 : ℝ) 16 := by
  classical
  rw [frequently_atTop]
  intro n₀
  obtain ⟨x, c1, c2, c3, c4⟩ :=
    ((eventually_ge_atTop (2 ^ 64)).and <|
      (eventually_sqrt_mul_log_sq_le 100000).and <|
      ((tendsto_sub_atTop_nat 1).eventually eventually_le_primeCounting).and <|
      eventually_ge_atTop (n₀ * n₀)).exists
  by_contra hcon
  push Not at hcon
  have hinf := Nat.infinite_setOfPred_prime
  -- basic sizes
  have hx1 : (1 : ℝ) ≤ x := by
    have : 1 ≤ x := le_trans (by norm_num) c1
    exact_mod_cast this
  have hx3 : 3 ≤ x := le_trans (by norm_num) c1
  set L := log (x : ℝ) with hLdef
  have hL1 : 1 ≤ L := by
    have h64 : ((2 : ℝ) ^ 64) ≤ x := by exact_mod_cast c1
    have h1 : log ((2 : ℝ) ^ 64) ≤ L := log_le_log (by positivity) h64
    rw [log_pow] at h1
    have := log_two_gt_d9
    push_cast at h1
    linarith
  have hL0 : 0 < L := by linarith
  set r := √(x : ℝ) with hr
  have hr1 : 1 ≤ r := by rw [hr]; exact one_le_sqrt.2 hx1
  have hrr : r * r = x := mul_self_sqrt (by linarith)
  set ε : ℝ := 1 / 98304 with hε
  set G := ⌊ε * L⌋₊ with hG
  have hGle : (G : ℝ) ≤ ε * L := Nat.floor_le (by positivity)
  have hGlt : ε * L < G + 1 := Nat.lt_floor_add_one _
  set K := Nat.count Nat.Prime x with hK
  set I := range (K - 1) with hI
  set small := {n ∈ I | primeGap n ≤ G} with hsmall
  set large := {n ∈ I | 8 * L < primeGap n} with hlarge
  -- every index is small, large or below `√x`
  have hcover : I ⊆ small ∪ large ∪ range (Nat.sqrt x + 1) := by
    intro n hn
    by_contra hnot
    simp only [mem_union, hsmall, hlarge, mem_filter, mem_range, hn, true_and, not_or, not_lt,
      not_le] at hnot
    obtain ⟨⟨hgapG, hgapL⟩, hns⟩ := hnot
    have hn₀ : n₀ ≤ n := by
      have : n₀ ≤ Nat.sqrt x := Nat.le_sqrt.2 c4
      omega
    have hnn : x < n * n := Nat.sqrt_lt.1 (by omega)
    have hnx : n < x := by
      have h1 : Nat.nth Nat.Prime n < x := Nat.nth_lt_of_lt_count (by
        rw [hI, mem_range] at hn; omega)
      have h2 : n ≤ Nat.nth Nat.Prime n := (Nat.nth_strictMono hinf).id_le n
      omega
    have hn0 : (0 : ℝ) < n := by
      have : 0 < n := by
        rcases Nat.eq_zero_or_pos n with rfl | h
        · omega
        · exact h
      exact_mod_cast this
    have hlogn1 : L < 2 * log (n : ℝ) := by
      have h1 : (x : ℝ) < (n : ℝ) * n := by exact_mod_cast hnn
      have h2 : L < log ((n : ℝ) * n) := log_lt_log (by linarith) h1
      rw [log_mul hn0.ne' hn0.ne'] at h2
      linarith
    have hlogn2 : log (n : ℝ) ≤ L := log_le_log hn0 (by exact_mod_cast hnx.le)
    have hlogn0 : 0 < log (n : ℝ) := by linarith
    have hgap1 : ε * L < primeGap n := by
      have : (G : ℝ) + 1 ≤ primeGap n := by exact_mod_cast hgapG
      linarith
    refine hcon n hn₀ ⟨?_, ?_⟩
    · rw [normalizedGap, le_div_iff₀ hlogn0]
      have : ε * log (n : ℝ) ≤ ε * L := mul_le_mul_of_nonneg_left hlogn2 (by positivity)
      linarith
    · rw [normalizedGap, div_le_iff₀ hlogn0]
      linarith
  have hcard : (K : ℝ) - 1 ≤ #small + #large + (r + 1) := by
    have h1 : #I ≤ #small + #large + (Nat.sqrt x + 1) := by
      refine (card_le_card hcover).trans ((card_union_le _ _).trans ?_)
      refine add_le_add (card_union_le _ _) ?_
      rw [card_range]
    rw [hI, card_range] at h1
    have h2 : ((K - 1 : ℕ) : ℝ) ≤ #small + #large + ((Nat.sqrt x : ℝ) + 1) := by
      exact_mod_cast h1
    have h3 : (Nat.sqrt x : ℝ) ≤ r := nat_sqrt_le_real_sqrt
    have h4 : (K : ℝ) - 1 ≤ ((K - 1 : ℕ) : ℝ) := by
      rcases Nat.eq_zero_or_pos K with h | h
      · rw [h]; norm_num
      · rw [Nat.cast_sub h]; norm_num
    linarith
  -- lower bound for the number of primes
  have hKlow : ((x : ℝ) - 1) / (2 * L) ≤ K := by
    have hK' : Nat.primeCounting (x - 1) = K := Nat.primeCounting_sub_one x
    rw [hK'] at c3
    have hxm : ((x - 1 : ℕ) : ℝ) = (x : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega)]; norm_num
    rw [hxm] at c3
    refine le_trans ?_ c3
    have hlogm : 0 < log ((x : ℝ) - 1) := log_pos (by
      have : (3 : ℝ) ≤ x := by exact_mod_cast hx3
      linarith)
    have hlogle : log ((x : ℝ) - 1) ≤ L := log_le_log (by linarith [exp_pos (log ((x:ℝ) - 1)),
      (show (3 : ℝ) ≤ x by exact_mod_cast hx3)]) (by linarith)
    exact div_le_div_of_nonneg_left (by linarith) (by linarith) (by linarith)
  -- few large gaps
  have hlargeB : (#large : ℝ) * (8 * L) ≤ x := by
    have h1 : #large • (8 * L) ≤ ∑ n ∈ large, (primeGap n : ℝ) :=
      card_nsmul_le_sum _ _ _ fun n hn => (mem_filter.1 hn).2.le
    have h2 : ∑ n ∈ large, (primeGap n : ℝ) ≤ ∑ n ∈ I, (primeGap n : ℝ) :=
      sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => Nat.cast_nonneg _
    have h3 : ∑ n ∈ I, (primeGap n : ℝ) ≤ x := by
      exact_mod_cast sum_primeGap_le x
    rw [nsmul_eq_mul] at h1
    linarith
  -- few small gaps
  have hsmallB : (#small : ℝ) ≤ G * (1 + 2 * r) + 4096 * (x / L ^ 2) * (3 * G) := by
    have hmaps : ∀ n ∈ small, primeGap n ∈ Icc 1 G := by
      intro n hn
      rw [hsmall, mem_filter] at hn
      rw [mem_Icc]
      refine ⟨?_, hn.2⟩
      have hlt : Nat.nth Nat.Prime n < Nat.nth Nat.Prime (n + 1) :=
        Nat.nth_strictMono hinf (Nat.lt_succ_self n)
      unfold primeGap
      omega
    have h1 : #small = ∑ g ∈ Icc 1 G, #{n ∈ small | primeGap n = g} :=
      card_eq_sum_card_fiberwise hmaps
    have h2 : ∀ g ∈ Icc 1 G, ((#{n ∈ small | primeGap n = g} : ℕ) : ℝ) ≤
        1 + 2 * r + 4096 * (∏ p ∈ g.primeFactors, (1 - 1 / (p : ℝ))⁻¹) * (x / L ^ 2) := by
      intro g hg
      have hsub : {n ∈ small | primeGap n = g} ⊆ {n ∈ I | primeGap n = g} :=
        filter_subset_filter _ (filter_subset _ _)
      have h3 := (card_le_card hsub).trans (card_primeGap_eq_le x g)
      exact le_trans (by exact_mod_cast h3)
        (card_prime_pairs_le_explicit x g c1 (mem_Icc.1 hg).1)
    have h4 := sum_prod_primeFactors_inv_le G
    have hxL : 0 ≤ (x : ℝ) / L ^ 2 := by positivity
    calc (#small : ℝ) = ∑ g ∈ Icc 1 G, ((#{n ∈ small | primeGap n = g} : ℕ) : ℝ) := by
          rw [h1]; push_cast; rfl
      _ ≤ ∑ g ∈ Icc 1 G,
            (1 + 2 * r + 4096 * (∏ p ∈ g.primeFactors, (1 - 1 / (p : ℝ))⁻¹) * (x / L ^ 2)) :=
          sum_le_sum h2
      _ = G * (1 + 2 * r) + 4096 * (x / L ^ 2) *
            ∑ g ∈ Icc 1 G, ∏ p ∈ g.primeFactors, (1 - 1 / (p : ℝ))⁻¹ := by
          have ha : ∑ _g ∈ Icc 1 G, (1 + 2 * r) = G * (1 + 2 * r) := by simp; ring
          have hb : ∑ g ∈ Icc 1 G,
              4096 * (∏ p ∈ g.primeFactors, (1 - 1 / (p : ℝ))⁻¹) * (x / L ^ 2) =
              4096 * (x / L ^ 2) * ∑ g ∈ Icc 1 G, ∏ p ∈ g.primeFactors, (1 - 1 / (p : ℝ))⁻¹ := by
            rw [mul_sum]; exact sum_congr rfl fun g _ => by ring
          rw [sum_add_distrib, ha, hb]
      _ ≤ G * (1 + 2 * r) + 4096 * (x / L ^ 2) * (3 * G) := by
          have := mul_le_mul_of_nonneg_left h4 (by positivity : 0 ≤ 4096 * ((x : ℝ) / L ^ 2))
          linarith
  -- put everything together, after multiplying by `L`
  have hQ : 100000 * (r * L ^ 2) ≤ x := by rw [← mul_assoc]; exact c2
  have hLsq : L ≤ L ^ 2 := by nlinarith
  have hrL : 0 ≤ r * L ^ 2 := by positivity
  have e1 : (x : ℝ) - 1 ≤ 2 * L * K := by
    rw [div_le_iff₀ (by positivity)] at hKlow; linarith
  have e2 : (#small : ℝ) * L ≤ ε * L ^ 2 * (1 + 2 * r) + x / 8 := by
    have h1 : (#small : ℝ) * L ≤ (G * (1 + 2 * r) + 4096 * (x / L ^ 2) * (3 * G)) * L :=
      mul_le_mul_of_nonneg_right hsmallB hL0.le
    have h2 : (G : ℝ) * (1 + 2 * r) * L ≤ ε * L * (1 + 2 * r) * L :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hGle (by linarith)) hL0.le
    have h3 : 4096 * ((x : ℝ) / L ^ 2) * (3 * G) * L ≤ 4096 * (x / L ^ 2) * (3 * (ε * L)) * L := by
      have : 0 ≤ 4096 * ((x : ℝ) / L ^ 2) := by positivity
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (by linarith) this) hL0.le
    have h4 : 4096 * ((x : ℝ) / L ^ 2) * (3 * (ε * L)) * L = x / 8 := by
      rw [hε]; field_simp; norm_num
    have h5 : (G * (1 + 2 * r) + 4096 * ((x : ℝ) / L ^ 2) * (3 * G)) * L =
        G * (1 + 2 * r) * L + 4096 * (x / L ^ 2) * (3 * G) * L := by ring
    have h6 : ε * L * (1 + 2 * r) * L = ε * L ^ 2 * (1 + 2 * r) := by ring
    calc (#small : ℝ) * L ≤ (G * (1 + 2 * r) + 4096 * ((x : ℝ) / L ^ 2) * (3 * G)) * L := h1
      _ = G * (1 + 2 * r) * L + 4096 * (x / L ^ 2) * (3 * G) * L := h5
      _ ≤ ε * L * (1 + 2 * r) * L + 4096 * (x / L ^ 2) * (3 * (ε * L)) * L := add_le_add h2 h3
      _ = ε * L ^ 2 * (1 + 2 * r) + x / 8 := by rw [h4, h6]
  have e3 : (#large : ℝ) * L ≤ x / 8 := by linarith
  have e4 : ((K : ℝ) - 1) * L ≤ #small * L + #large * L + (r + 1) * L := by
    have := mul_le_mul_of_nonneg_right hcard hL0.le
    linarith
  -- the lower order terms are all at most `r L²`
  have t1 : r * L ≤ r * L ^ 2 := mul_le_mul_of_nonneg_left hLsq (by linarith)
  have t2 : L ≤ r * L ^ 2 := by nlinarith
  have t3 : L ^ 2 ≤ r * L ^ 2 := by nlinarith
  have t4 : ε * L ^ 2 * (1 + 2 * r) ≤ r * L ^ 2 := by
    rw [hε]; nlinarith
  have hx0 : (0 : ℝ) < x := by linarith
  have e5 : ((K : ℝ) - 1) * L = K * L - L := by ring
  have e6 : (r + 1) * L = r * L + L := by ring
  have e7 : 2 * L * (K : ℝ) = 2 * (K * L) := by ring
  have e8 : (3 : ℝ) ≤ x := by exact_mod_cast hx3
  linarith
