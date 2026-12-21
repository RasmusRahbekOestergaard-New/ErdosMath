import Erdos5.Defs
import Erdos5.Westzynthius
import Erdos5.TwinSieve

/-!
# A positive finite limit point of the normalised prime gaps

Erdős (1955) and Ricci (1956) showed that the set `S` of limit points of
`(p (n+1) - p n) / log n` has positive Lebesgue measure.  This file proves the first half of
their argument, which already gives a limit point that is neither `0` nor `∞`:

  **`S ∩ [1/98304, 16] ≠ ∅`.**

Among the primes below `x` there are about `x / log x` gaps.  By Selberg's sieve bound for prime
pairs (`Erdos5.card_prime_pairs_le`) and the bounded average of `d / φ(d)`, at most
`(1/8 + o(1)) x / log x` of them are smaller than `ε log x` with `ε = 1/98304`; since the gaps
sum to at most `x`, at most `x / (8 log x)` are larger than `8 log x`.  Hence a positive
proportion of the gaps lies in `[ε log x, 8 log x]`, and compactness gives a limit point.
-/

open Finset Filter Real
open scoped Topology

namespace Erdos5

/-! ### Fourth roots in `ℕ` -/

theorem sqrt_sqrt_pow_le (n : ℕ) : (Nat.sqrt (Nat.sqrt n)) ^ 4 ≤ n := by
  have h1 : Nat.sqrt (Nat.sqrt n) ^ 2 ≤ Nat.sqrt n := Nat.sqrt_le' _
  have h2 : Nat.sqrt n ^ 2 ≤ n := Nat.sqrt_le' _
  calc Nat.sqrt (Nat.sqrt n) ^ 4 = (Nat.sqrt (Nat.sqrt n) ^ 2) ^ 2 := by ring
    _ ≤ Nat.sqrt n ^ 2 := Nat.pow_le_pow_left h1 2
    _ ≤ n := h2

theorem lt_sqrt_sqrt_succ_pow (n : ℕ) : n < (Nat.sqrt (Nat.sqrt n) + 1) ^ 4 := by
  have h1 : Nat.sqrt n < (Nat.sqrt (Nat.sqrt n) + 1) ^ 2 := Nat.lt_succ_sqrt' _
  have h2 : n < (Nat.sqrt n + 1) ^ 2 := Nat.lt_succ_sqrt' _
  calc n < (Nat.sqrt n + 1) ^ 2 := h2
    _ ≤ ((Nat.sqrt (Nat.sqrt n) + 1) ^ 2) ^ 2 := Nat.pow_le_pow_left h1 2
    _ = _ := by ring

/-! ### Prime pairs -/

open Classical in
/-- For odd `g` there is at most one `n` with `n` and `n + g` both prime (namely `n = 2`). -/
theorem card_prime_pairs_odd (x g : ℕ) (hg : Odd g) :
    #{n ∈ range x | n.Prime ∧ (n + g).Prime} ≤ 1 := by
  have hsub : {n ∈ range x | n.Prime ∧ (n + g).Prime} ⊆ {2} := by
    intro n hn
    rw [mem_filter] at hn
    rw [mem_singleton]
    obtain ⟨-, hn1, hn2⟩ := hn
    rcases hn1.eq_two_or_odd' with h | h
    · exact h
    · have heven : Even (n + g) := h.add_odd hg
      have := (Nat.Prime.even_iff hn2).1 heven
      have := hn1.two_le
      obtain ⟨k, hk⟩ := hg
      omega
  simpa using card_le_card hsub

open Classical in
/-- **Prime pairs, explicit form.** For `x ≥ 2 ^ 64` and every `g ≥ 1`, the number of `n < x`
with `n` and `n + g` prime is at most
`1 + 2 √x + 4096 · ∏_{p ∣ g} (1 - 1/p)⁻¹ · x / log² x`. -/
theorem card_prime_pairs_le_explicit (x g : ℕ) (hx : 2 ^ 64 ≤ x) (hg : 1 ≤ g) :
    ((#{n ∈ range x | n.Prime ∧ (n + g).Prime} : ℕ) : ℝ) ≤
      1 + 2 * √(x : ℝ) +
        4096 * (∏ p ∈ g.primeFactors, (1 - 1 / (p : ℝ))⁻¹) * (x / log x ^ 2) := by
  have hx1 : (1 : ℝ) ≤ x := by
    have : 1 ≤ x := le_trans (by norm_num) hx
    exact_mod_cast this
  have hL : 64 * log 2 ≤ log (x : ℝ) := by
    have : ((2 : ℝ) ^ 64) ≤ x := by exact_mod_cast hx
    calc 64 * log 2 = log ((2 : ℝ) ^ 64) := by rw [log_pow]; norm_num
      _ ≤ log x := log_le_log (by positivity) this
  have hlog2 : 0 < log (2 : ℝ) := log_pos (by norm_num)
  have hLpos : 0 < log (x : ℝ) := by linarith
  have hw : 0 ≤ ∏ p ∈ g.primeFactors, (1 - 1 / (p : ℝ))⁻¹ :=
    prod_nonneg fun p hp => by
      have : (2 : ℝ) ≤ p := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le
      have : 1 / (p : ℝ) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) this
      rw [inv_nonneg]; linarith
  have hmain_nonneg : 0 ≤ 4096 * (∏ p ∈ g.primeFactors, (1 - 1 / (p : ℝ))⁻¹) *
      (x / log x ^ 2) := by positivity
  rcases Nat.even_or_odd g with hev | hodd
  swap
  · have h1 : ((#{n ∈ range x | n.Prime ∧ (n + g).Prime} : ℕ) : ℝ) ≤ 1 := by
      exact_mod_cast card_prime_pairs_odd x g hodd
    have : 0 ≤ √(x : ℝ) := sqrt_nonneg _
    linarith
  set Y := Nat.sqrt (Nat.sqrt (Nat.sqrt x)) with hY
  set V := Nat.sqrt (Nat.sqrt Y) with hV
  have hY8 : Y ^ 8 ≤ x := by
    have h1 : Y ^ 2 ≤ Nat.sqrt (Nat.sqrt x) := Nat.sqrt_le' _
    calc Y ^ 8 = (Y ^ 2) ^ 4 := by ring
      _ ≤ Nat.sqrt (Nat.sqrt x) ^ 4 := Nat.pow_le_pow_left h1 4
      _ ≤ x := sqrt_sqrt_pow_le x
  have hxY : x < (Y + 1) ^ 8 := by
    have h1 : Nat.sqrt (Nat.sqrt x) < (Y + 1) ^ 2 := Nat.lt_succ_sqrt' _
    calc x < (Nat.sqrt (Nat.sqrt x) + 1) ^ 4 := lt_sqrt_sqrt_succ_pow x
      _ ≤ ((Y + 1) ^ 2) ^ 4 := Nat.pow_le_pow_left h1 4
      _ = _ := by ring
  have hYV : Y < (V + 1) ^ 4 := lt_sqrt_sqrt_succ_pow Y
  have hxV : x < (V + 1) ^ 32 := by
    calc x < (Y + 1) ^ 8 := hxY
      _ ≤ ((V + 1) ^ 4) ^ 8 := Nat.pow_le_pow_left hYV 8
      _ = _ := by ring
  have hV1 : 1 ≤ V := by
    by_contra h
    have : V = 0 := by omega
    rw [this] at hxV
    have : (1 : ℕ) ≤ 2 ^ 64 := by norm_num
    omega
  have hY1 : 1 ≤ Y := by
    by_contra h
    have : Y = 0 := by omega
    rw [this] at hxY
    have : (1 : ℕ) ≤ 2 ^ 64 := by norm_num
    omega
  have hVY : (V * V) ^ 2 ≤ Y := by
    have h1 : V * V ≤ Nat.sqrt Y := Nat.sqrt_le _
    calc (V * V) ^ 2 ≤ Nat.sqrt Y ^ 2 := Nat.pow_le_pow_left h1 2
      _ ≤ Y := Nat.sqrt_le' _
  have hsieve := card_prime_pairs_le g x Y hev hY1 (by omega) V hV1 hVY
  -- the harmonic sum
  have hV1' : (1 : ℝ) ≤ V := by exact_mod_cast hV1
  have hH : log (x : ℝ) / 64 ≤ ∑ a ∈ Icc 1 V, 1 / (a : ℝ) := by
    have h1 := Erdos5.SieveAux.log_le_sum_inv (V : ℝ) hV1'
    rw [Nat.floor_natCast] at h1
    simp_rw [← one_div] at h1
    refine le_trans ?_ h1
    have h2 : (x : ℝ) ≤ (2 * V) ^ 32 := by
      have : x ≤ (2 * V) ^ 32 := hxV.le.trans (Nat.pow_le_pow_left (by omega) 32)
      exact_mod_cast this
    have h3 : log (x : ℝ) ≤ 32 * (log 2 + log V) := by
      calc log (x : ℝ) ≤ log (((2 : ℝ) * V) ^ 32) := log_le_log (by linarith) h2
        _ = 32 * (log 2 + log V) := by
            rw [log_pow, log_mul (by norm_num) (by positivity)]; norm_num
    linarith
  have hHpos : 0 < ∑ a ∈ Icc 1 V, 1 / (a : ℝ) := lt_of_lt_of_le (by positivity) hH
  have hY4 : (Y : ℝ) ^ 4 ≤ √(x : ℝ) := by
    refine le_sqrt_of_sq_le ?_
    have : (Y ^ 4) ^ 2 ≤ x := by rw [← pow_mul]; exact hY8
    exact_mod_cast this
  have hYle : (Y : ℝ) ≤ (Y : ℝ) ^ 4 := by
    have : Y ≤ Y ^ 4 := Nat.le_self_pow (by norm_num) Y
    exact_mod_cast this
  have hterm : (x : ℝ) * (∏ p ∈ g.primeFactors, (1 - 1 / (p : ℝ))⁻¹) /
      (∑ a ∈ Icc 1 V, 1 / (a : ℝ)) ^ 2 ≤
      4096 * (∏ p ∈ g.primeFactors, (1 - 1 / (p : ℝ))⁻¹) * (x / log x ^ 2) := by
    have hsq : (log (x : ℝ) / 64) ^ 2 ≤ (∑ a ∈ Icc 1 V, 1 / (a : ℝ)) ^ 2 :=
      pow_le_pow_left₀ (by positivity) hH 2
    calc (x : ℝ) * (∏ p ∈ g.primeFactors, (1 - 1 / (p : ℝ))⁻¹) /
          (∑ a ∈ Icc 1 V, 1 / (a : ℝ)) ^ 2
        ≤ (x : ℝ) * (∏ p ∈ g.primeFactors, (1 - 1 / (p : ℝ))⁻¹) / (log (x : ℝ) / 64) ^ 2 :=
          div_le_div_of_nonneg_left (by positivity) (by positivity) hsq
      _ = _ := by field_simp; ring
  linarith

/-! ### Counting gaps -/

open Classical in
/-- The number of gaps of size exactly `g` among the primes below `x` is at most the number of
prime pairs `n, n + g` with `n < x`. -/
theorem card_primeGap_eq_le (x g : ℕ) :
    #{n ∈ range (Nat.count Nat.Prime x - 1) | primeGap n = g} ≤
      #{n ∈ range x | n.Prime ∧ (n + g).Prime} := by
  have hinf := Nat.infinite_setOfPred_prime
  refine card_le_card_of_injOn (Nat.nth Nat.Prime) ?_ ?_
  · intro n hn
    simp only [coe_filter, mem_range, Set.mem_ofPred_eq] at hn ⊢
    have hlt : Nat.nth Nat.Prime n < x := Nat.nth_lt_of_lt_count (by omega)
    have hmono : Nat.nth Nat.Prime n < Nat.nth Nat.Prime (n + 1) :=
      Nat.nth_strictMono hinf (Nat.lt_succ_self n)
    refine ⟨hlt, Nat.prime_nth_prime n, ?_⟩
    have : Nat.nth Nat.Prime n + g = Nat.nth Nat.Prime (n + 1) := by
      have := hn.2; unfold primeGap at this; omega
    rw [this]
    exact Nat.prime_nth_prime _
  · exact fun a _ b _ h => (Nat.nth_strictMono hinf).injective h

/-- The gaps between the primes below `x` sum to at most `x`. -/
theorem sum_primeGap_le (x : ℕ) :
    ∑ n ∈ range (Nat.count Nat.Prime x - 1), primeGap n ≤ x := by
  have hinf := Nat.infinite_setOfPred_prime
  have hmono : Monotone (Nat.nth Nat.Prime) := (Nat.nth_strictMono hinf).monotone
  unfold primeGap
  rw [sum_range_tsub hmono]
  rcases Nat.eq_zero_or_pos (Nat.count Nat.Prime x) with h | h
  · rw [h]; simp
  · have hlt : Nat.nth Nat.Prime (Nat.count Nat.Prime x - 1) < x :=
      Nat.nth_lt_of_lt_count (by omega)
    omega

/-- `K √x log² x ≤ x` for large `x`. -/
theorem eventually_sqrt_mul_log_sq_le (K : ℝ) :
    ∀ᶠ x : ℕ in atTop, K * √(x : ℝ) * log x ^ 2 ≤ x := by
  have hK : (0 : ℝ) < 1 / (|K| + 1) := by positivity
  have h := (tendsto_natCast_atTop_atTop (R := ℝ)).eventually
    ((isLittleO_log_rpow_atTop (r := 1 / 4) (by norm_num)).bound hK)
  filter_upwards [h, eventually_ge_atTop 1] with x hx hx1
  have hx1' : (1 : ℝ) ≤ x := by exact_mod_cast hx1
  have hx0 : (0 : ℝ) ≤ x := by linarith
  have hlog : 0 ≤ log (x : ℝ) := log_nonneg hx1'
  set u : ℝ := (x : ℝ) ^ (1 / 4 : ℝ) with hu
  have hu0 : 0 ≤ u := rpow_nonneg hx0 _
  have hu2 : u ^ 2 = √(x : ℝ) := by
    rw [hu, ← rpow_natCast, ← rpow_mul hx0, sqrt_eq_rpow]; norm_num
  have hu4 : u ^ 4 = x := by
    rw [hu, ← rpow_natCast, ← rpow_mul hx0]; norm_num
  rw [norm_of_nonneg hlog, norm_of_nonneg hu0] at hx
  have hc0 : 0 < |K| + 1 := by positivity
  have h1 : (|K| + 1) * log (x : ℝ) ≤ u := by
    rw [one_div, inv_mul_eq_div, le_div_iff₀ hc0] at hx
    linarith
  have h2 : log (x : ℝ) ≤ u := by nlinarith [abs_nonneg K]
  have h3 : K * log (x : ℝ) ≤ u := by nlinarith [le_abs_self K]
  rw [← hu2]
  calc K * u ^ 2 * log (x : ℝ) ^ 2 = u ^ 2 * (K * log (x : ℝ)) * log (x : ℝ) := by ring
    _ ≤ u ^ 2 * u * u := by
        refine mul_le_mul (mul_le_mul_of_nonneg_left h3 (by positivity)) h2 hlog (by positivity)
    _ = u ^ 4 := by ring
    _ = x := hu4

/-! ### The theorem -/

set_option maxHeartbeats 1000000 in
/-- Infinitely many normalised prime gaps lie in `[1/98304, 16]`. -/
theorem frequently_normalizedGap_mem_Icc :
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

/-- **A positive finite limit point** (first half of the Erdős–Ricci theorem): the set `S` of
limit points of the normalised prime gaps meets `[1/98304, 16]`. -/
theorem exists_mem_limitPointSet_Icc :
    ∃ c ∈ limitPointSet, (1 / 98304 : ℝ) ≤ c ∧ c ≤ 16 := by
  obtain ⟨c, hc, hcl⟩ :=
    isCompact_Icc.exists_mapClusterPt_of_frequently frequently_normalizedGap_mem_Icc
  exact ⟨c, hcl, hc.1, hc.2⟩

/-- `S` contains a point that is neither `0` nor `∞`. -/
theorem exists_pos_mem_limitPointSet : ∃ c ∈ limitPointSet, 0 < c := by
  obtain ⟨c, hc, h1, -⟩ := exists_mem_limitPointSet_Icc
  exact ⟨c, hc, lt_of_lt_of_le (by norm_num) h1⟩

end Erdos5
