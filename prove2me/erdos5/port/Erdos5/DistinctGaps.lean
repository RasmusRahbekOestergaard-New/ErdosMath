import Erdos5.PositiveLimitPoint
import Erdos5.SecondMoment

/-!
# Many distinct gap sizes

Among the gaps between primes below `x`, those of indices `n ≥ x / log² x` and of size in
`(ε log x, 32 log x]` (the "good" ones) number at least `x / (8 log x)`, and they take at least
`c log x` distinct values.  The second statement is the heart of the Erdős–Ricci theorem: if
the good gaps took only few values `g`, the sieve bound for prime pairs `n, n + g`, summed over
these `g` with the Cauchy–Schwarz inequality and the second moment of `g / φ(g)`, would not
leave room for `x / (8 log x)` of them.
-/

open Finset Filter Real
open scoped Topology

namespace Erdos5

/-- The indices `n` of the gaps between consecutive primes below `x`. -/
noncomputable def gapIndices (x : ℕ) : Finset ℕ := range (Nat.count Nat.Prime x - 1)

open Classical in
/-- The good indices: `n ≥ x / log² x` and `ε log x < p (n+1) - p n ≤ 32 log x`,
with `ε = 1/393216`. -/
noncomputable def goodIndices (x : ℕ) : Finset ℕ :=
  {n ∈ gapIndices x | (x : ℝ) / log x ^ 2 ≤ n ∧ 1 / 393216 * log (x : ℝ) < primeGap n ∧
    (primeGap n : ℝ) ≤ 32 * log x}

theorem one_le_primeGap (n : ℕ) : 1 ≤ primeGap n := by
  have hlt : Nat.nth Nat.Prime n < Nat.nth Nat.Prime (n + 1) :=
    Nat.nth_strictMono Nat.infinite_setOfPred_prime (Nat.lt_succ_self n)
  unfold primeGap
  omega

open Classical in
/-- The number of gaps below `x` whose size lies in a finite set `E` is at most
`|E| (1 + 2 √x) + 4096 (x / log² x) ∑_{g ∈ E} g / φ(g)`. -/
theorem card_gap_mem_le (x : ℕ) (hx : 2 ^ 64 ≤ x) (E : Finset ℕ) (hE : ∀ g ∈ E, 1 ≤ g)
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

set_option maxHeartbeats 1000000 in
/-- At least `x / (8 log x)` of the gaps below `x` are good. -/
theorem eventually_le_card_goodIndices :
    ∀ᶠ x : ℕ in atTop, (x : ℝ) / (8 * log x) ≤ #(goodIndices x) := by
  classical
  filter_upwards [eventually_ge_atTop (2 ^ 64), eventually_sqrt_mul_log_sq_le 100000,
    (tendsto_sub_atTop_nat 1).eventually eventually_le_primeCounting] with x c1 c2 c3
  have hx1 : (1 : ℝ) ≤ x := by
    have : 1 ≤ x := le_trans (by norm_num) c1
    exact_mod_cast this
  have hx3 : 3 ≤ x := le_trans (by norm_num) c1
  set L := log (x : ℝ) with hLdef
  have hL16 : 16 ≤ L := by
    have h64 : ((2 : ℝ) ^ 64) ≤ x := by exact_mod_cast c1
    have h1 : log ((2 : ℝ) ^ 64) ≤ L := log_le_log (by positivity) h64
    rw [log_pow] at h1
    have := log_two_gt_d9
    push_cast at h1
    linarith
  have hL0 : 0 < L := by linarith
  set r := √(x : ℝ) with hr
  have hr1 : 1 ≤ r := by rw [hr]; exact one_le_sqrt.2 hx1
  set ε : ℝ := 1 / 393216 with hε
  set G := ⌊ε * L⌋₊ with hG
  have hGle : (G : ℝ) ≤ ε * L := Nat.floor_le (by positivity)
  set K := Nat.count Nat.Prime x with hK
  set I := gapIndices x with hI
  set small := {n ∈ I | primeGap n ≤ G} with hsmall
  set large := {n ∈ I | 32 * L < primeGap n} with hlarge
  set B := ⌊(x : ℝ) / L ^ 2⌋₊ with hB
  have hBle : (B : ℝ) ≤ x / L ^ 2 := Nat.floor_le (by positivity)
  have hcover : I ⊆ small ∪ large ∪ range (B + 1) ∪ goodIndices x := by
    intro n hn
    rw [mem_union, mem_union, mem_union]
    by_cases k1 : (x : ℝ) / L ^ 2 ≤ n
    swap
    · refine Or.inl (Or.inr (mem_range.2 ?_))
      have : n ≤ B := Nat.le_floor (not_le.1 k1).le
      omega
    by_cases k2 : 1 / 393216 * L < primeGap n
    swap
    · refine Or.inl (Or.inl (Or.inl (mem_filter.2 ⟨hn, ?_⟩)))
      exact Nat.le_floor (not_lt.1 k2)
    by_cases k3 : (primeGap n : ℝ) ≤ 32 * L
    · exact Or.inr (mem_filter.2 ⟨hn, k1, k2, k3⟩)
    · exact Or.inl (Or.inl (Or.inr (mem_filter.2 ⟨hn, not_le.1 k3⟩)))
  have hcard : (K : ℝ) - 1 ≤ #small + #large + (x / L ^ 2 + 1) + #(goodIndices x) := by
    have h1 : #I ≤ #small + #large + (B + 1) + #(goodIndices x) := by
      refine (card_le_card hcover).trans ((card_union_le _ _).trans ?_)
      refine add_le_add ((card_union_le _ _).trans ?_) le_rfl
      refine add_le_add (card_union_le _ _) ?_
      rw [card_range]
    rw [hI, gapIndices, card_range] at h1
    have h2 : ((K - 1 : ℕ) : ℝ) ≤ #small + #large + ((B : ℝ) + 1) + #(goodIndices x) := by
      exact_mod_cast h1
    have h4 : (K : ℝ) - 1 ≤ ((K - 1 : ℕ) : ℝ) := by
      rcases Nat.eq_zero_or_pos K with h | h
      · rw [h]; norm_num
      · rw [Nat.cast_sub h]; norm_num
    linarith
  have hKlow : ((x : ℝ) - 1) / (2 * L) ≤ K := by
    have hK' : Nat.primeCounting (x - 1) = K := Nat.primeCounting_sub_one x
    rw [hK'] at c3
    have hxm : ((x - 1 : ℕ) : ℝ) = (x : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega)]; norm_num
    rw [hxm] at c3
    refine le_trans ?_ c3
    have hx3' : (3 : ℝ) ≤ x := by exact_mod_cast hx3
    have hlogm : 0 < log ((x : ℝ) - 1) := log_pos (by linarith)
    have hlogle : log ((x : ℝ) - 1) ≤ L := log_le_log (by linarith) (by linarith)
    exact div_le_div_of_nonneg_left (by linarith) (by linarith) (by linarith)
  have hlargeB : (#large : ℝ) * (32 * L) ≤ x := by
    have h1 : #large • (32 * L) ≤ ∑ n ∈ large, (primeGap n : ℝ) :=
      card_nsmul_le_sum _ _ _ fun n hn => (mem_filter.1 hn).2.le
    have h2 : ∑ n ∈ large, (primeGap n : ℝ) ≤ ∑ n ∈ I, (primeGap n : ℝ) :=
      sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => Nat.cast_nonneg _
    have h3 : ∑ n ∈ I, (primeGap n : ℝ) ≤ x := by
      exact_mod_cast sum_primeGap_le x
    rw [nsmul_eq_mul] at h1
    linarith
  have hsmallB : (#small : ℝ) ≤ G * (1 + 2 * r) + 4096 * (x / L ^ 2) * (3 * G) := by
    have h0 := card_gap_mem_le x c1 (Icc 1 G) (fun g hg => (mem_Icc.1 hg).1) small
      (filter_subset _ _) (fun n hn => mem_Icc.2 ⟨one_le_primeGap n, (mem_filter.1 hn).2⟩)
    have h4 := sum_prod_primeFactors_inv_le G
    rw [Nat.card_Icc, Nat.add_sub_cancel] at h0
    have := mul_le_mul_of_nonneg_left h4 (by positivity : 0 ≤ 4096 * ((x : ℝ) / L ^ 2))
    linarith
  have hQ : 100000 * (r * L ^ 2) ≤ x := by rw [← mul_assoc]; exact c2
  have hLsq : L ≤ L ^ 2 := by nlinarith
  have hrL : 0 ≤ r * L ^ 2 := by positivity
  have e1 : (x : ℝ) - 1 ≤ 2 * L * K := by
    rw [div_le_iff₀ (by positivity)] at hKlow; linarith
  have e2 : (#small : ℝ) * L ≤ ε * L ^ 2 * (1 + 2 * r) + x / 32 := by
    have h1 : (#small : ℝ) * L ≤ (G * (1 + 2 * r) + 4096 * (x / L ^ 2) * (3 * G)) * L :=
      mul_le_mul_of_nonneg_right hsmallB hL0.le
    have h2 : (G : ℝ) * (1 + 2 * r) * L ≤ ε * L * (1 + 2 * r) * L :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hGle (by linarith)) hL0.le
    have h3 : 4096 * ((x : ℝ) / L ^ 2) * (3 * G) * L ≤ 4096 * (x / L ^ 2) * (3 * (ε * L)) * L := by
      have : 0 ≤ 4096 * ((x : ℝ) / L ^ 2) := by positivity
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (by linarith) this) hL0.le
    have h4 : 4096 * ((x : ℝ) / L ^ 2) * (3 * (ε * L)) * L = x / 32 := by
      rw [hε]; field_simp; norm_num
    have h5 : (G * (1 + 2 * r) + 4096 * ((x : ℝ) / L ^ 2) * (3 * G)) * L =
        G * (1 + 2 * r) * L + 4096 * (x / L ^ 2) * (3 * G) * L := by ring
    have h6 : ε * L * (1 + 2 * r) * L = ε * L ^ 2 * (1 + 2 * r) := by ring
    calc (#small : ℝ) * L ≤ (G * (1 + 2 * r) + 4096 * ((x : ℝ) / L ^ 2) * (3 * G)) * L := h1
      _ = G * (1 + 2 * r) * L + 4096 * (x / L ^ 2) * (3 * G) * L := h5
      _ ≤ ε * L * (1 + 2 * r) * L + 4096 * (x / L ^ 2) * (3 * (ε * L)) * L := add_le_add h2 h3
      _ = ε * L ^ 2 * (1 + 2 * r) + x / 32 := by rw [h4, h6]
  have e3 : (#large : ℝ) * L ≤ x / 32 := by linarith
  have e4 : ((K : ℝ) - 1) * L ≤
      #small * L + #large * L + (x / L ^ 2 + 1) * L + #(goodIndices x) * L := by
    have := mul_le_mul_of_nonneg_right hcard hL0.le
    linarith
  have e9 : ((x : ℝ) / L ^ 2 + 1) * L ≤ x / 16 + L := by
    have h1 : (x : ℝ) / L ^ 2 * L = x / L := by field_simp
    have h2 : (x : ℝ) / L ≤ x / 16 := div_le_div_of_nonneg_left (by linarith) (by norm_num) hL16
    linarith [add_mul ((x : ℝ) / L ^ 2) 1 L]
  have t2 : L ≤ r * L ^ 2 := by nlinarith
  have t4 : ε * L ^ 2 * (1 + 2 * r) ≤ r * L ^ 2 := by
    rw [hε]; nlinarith
  have e5 : ((K : ℝ) - 1) * L = K * L - L := by ring
  have e7 : 2 * L * (K : ℝ) = 2 * (K * L) := by ring
  have e8 : (3 : ℝ) ≤ x := by exact_mod_cast hx3
  rw [div_le_iff₀ (by positivity)]
  have e10 : (#(goodIndices x) : ℝ) * (8 * L) = 8 * (#(goodIndices x) * L) := by ring
  rw [e10]
  have e1' : (x : ℝ) - 1 ≤ 2 * (K * L) := by rw [← e7]; exact e1
  have e11 : (K : ℝ) * L - L ≤
      #small * L + #large * L + (x / 16 + L) + #(goodIndices x) * L := by
    rw [← e5]
    exact e4.trans (add_le_add (add_le_add le_rfl e9) le_rfl)
  have key : ∀ A S Lg Gd T Q X : ℝ, X - 1 ≤ 2 * A → A - L ≤ S + Lg + (X / 16 + L) + Gd →
      S ≤ T + X / 32 → Lg ≤ X / 32 → L ≤ Q → T ≤ Q → 100000 * Q ≤ X → 3 ≤ X → X ≤ 8 * Gd := by
    intros; linarith
  exact key _ _ _ _ _ _ _ e1' e11 e2 e3 t2 t4 hQ e8

set_option maxHeartbeats 1000000 in
/-- **Many distinct gap sizes.** For large `x` the good gaps below `x` take at least
`c log x` distinct values, `c = 1 / (32 · 1769472²)`. -/
theorem eventually_le_card_image_primeGap :
    ∀ᶠ x : ℕ in atTop,
      1 / (32 * 1769472 ^ 2) * log (x : ℝ) ≤ #((goodIndices x).image primeGap) := by
  classical
  filter_upwards [eventually_ge_atTop (2 ^ 64), eventually_sqrt_mul_log_sq_le 100000,
    eventually_le_card_goodIndices] with x c1 c2 c3
  by_contra hcon
  push Not at hcon
  have hx1 : (1 : ℝ) ≤ x := by
    have : 1 ≤ x := le_trans (by norm_num) c1
    exact_mod_cast this
  set L := log (x : ℝ) with hLdef
  have hL16 : 16 ≤ L := by
    have h64 : ((2 : ℝ) ^ 64) ≤ x := by exact_mod_cast c1
    have h1 : log ((2 : ℝ) ^ 64) ≤ L := log_le_log (by positivity) h64
    rw [log_pow] at h1
    have := log_two_gt_d9
    push_cast at h1
    linarith
  have hL0 : 0 < L := by linarith
  set r := √(x : ℝ) with hr
  have hr1 : 1 ≤ r := by rw [hr]; exact one_le_sqrt.2 hx1
  set E := (goodIndices x).image primeGap with hE
  set D := ⌊32 * L⌋₊ with hD
  have hDle : (D : ℝ) ≤ 32 * L := Nat.floor_le (by positivity)
  have hED : E ⊆ Icc 1 D := by
    intro g hg
    obtain ⟨n, hn, rfl⟩ := mem_image.1 hg
    rw [goodIndices, mem_filter] at hn
    exact mem_Icc.2 ⟨one_le_primeGap n, Nat.le_floor hn.2.2.2⟩
  set W := ∑ g ∈ E, ∏ p ∈ g.primeFactors, (1 - 1 / (p : ℝ))⁻¹ with hW
  have hW0 : 0 ≤ W := sum_nonneg fun g _ => prod_nonneg fun p hp => by
    have : (2 : ℝ) ≤ p := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le
    have : 1 / (p : ℝ) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) this
    rw [inv_nonneg]; linarith
  have hcount := card_gap_mem_le x c1 E (fun g hg => (mem_Icc.1 (hED hg)).1) (goodIndices x)
    (filter_subset _ _) (fun n hn => mem_image_of_mem _ hn)
  -- Cauchy–Schwarz and the second moment
  have hCS : W ^ 2 ≤ #E * ∑ g ∈ E, (∏ p ∈ g.primeFactors, (1 - 1 / (p : ℝ))⁻¹) ^ 2 := by
    have := sum_mul_sq_le_sq_mul_sq E (fun _ => (1 : ℝ))
      (fun g => ∏ p ∈ g.primeFactors, (1 - 1 / (p : ℝ))⁻¹)
    simp only [one_mul, one_pow, sum_const, nsmul_eq_mul, mul_one] at this
    exact this
  have h2nd : ∑ g ∈ E, (∏ p ∈ g.primeFactors, (1 - 1 / (p : ℝ))⁻¹) ^ 2 ≤ 729 * D :=
    (sum_le_sum_of_subset_of_nonneg hED fun _ _ _ => sq_nonneg _).trans
      (sum_sq_prod_primeFactors_inv_le D)
  have hW2 : W ^ 2 ≤ (L / 65536) ^ 2 := by
    calc W ^ 2 ≤ #E * (729 * D) := hCS.trans (mul_le_mul_of_nonneg_left h2nd (Nat.cast_nonneg _))
      _ ≤ (1 / (32 * 1769472 ^ 2) * L) * (729 * (32 * L)) :=
          mul_le_mul hcon.le (by linarith) (by positivity) (by positivity)
      _ = (L / 65536) ^ 2 := by ring
  have hWle : W ≤ L / 65536 := by
    exact (abs_le_of_sq_le_sq' hW2 (by positivity)).2
  have hQ : 100000 * (r * L ^ 2) ≤ x := by rw [← mul_assoc]; exact c2
  have hx0 : (0 : ℝ) < x := by linarith
  -- multiply everything by `L`
  have e1 : (x : ℝ) / 8 ≤ #(goodIndices x) * L := by
    rw [div_le_iff₀ (by positivity)] at c3
    linarith
  have e2 : (#(goodIndices x) : ℝ) * L ≤
      1 / (32 * 1769472 ^ 2) * L * (1 + 2 * r) * L + x / 16 := by
    have h1 : (#(goodIndices x) : ℝ) * L ≤
        (#E * (1 + 2 * r) + 4096 * (x / L ^ 2) * W) * L :=
      mul_le_mul_of_nonneg_right hcount hL0.le
    have h2 : (#E : ℝ) * (1 + 2 * r) * L ≤ 1 / (32 * 1769472 ^ 2) * L * (1 + 2 * r) * L :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hcon.le (by linarith)) hL0.le
    have h3 : 4096 * ((x : ℝ) / L ^ 2) * W * L ≤ 4096 * (x / L ^ 2) * (L / 65536) * L := by
      have : 0 ≤ 4096 * ((x : ℝ) / L ^ 2) := by positivity
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hWle this) hL0.le
    have h4 : 4096 * ((x : ℝ) / L ^ 2) * (L / 65536) * L = x / 16 := by
      field_simp; norm_num
    have h5 : ((#E : ℝ) * (1 + 2 * r) + 4096 * (x / L ^ 2) * W) * L =
        #E * (1 + 2 * r) * L + 4096 * (x / L ^ 2) * W * L := by ring
    calc (#(goodIndices x) : ℝ) * L ≤ (#E * (1 + 2 * r) + 4096 * (x / L ^ 2) * W) * L := h1
      _ = #E * (1 + 2 * r) * L + 4096 * (x / L ^ 2) * W * L := h5
      _ ≤ 1 / (32 * 1769472 ^ 2) * L * (1 + 2 * r) * L +
            4096 * (x / L ^ 2) * (L / 65536) * L := add_le_add h2 h3
      _ = _ := by rw [h4]
  have t4 : 1 / (32 * 1769472 ^ 2) * L * (1 + 2 * r) * L ≤ r * L ^ 2 := by
    have h1 : (1 : ℝ) / (32 * 1769472 ^ 2) ≤ 1 / 3 := by norm_num
    have h2 : 1 + 2 * r ≤ 3 * r := by linarith
    have h3 : 0 ≤ L * L := by positivity
    calc 1 / (32 * 1769472 ^ 2) * L * (1 + 2 * r) * L
        = 1 / (32 * 1769472 ^ 2) * ((1 + 2 * r) * (L * L)) := by ring
      _ ≤ 1 / 3 * (3 * r * (L * L)) :=
          mul_le_mul h1 (mul_le_mul_of_nonneg_right h2 h3) (by positivity) (by norm_num)
      _ = r * L ^ 2 := by ring
  linarith

end Erdos5
