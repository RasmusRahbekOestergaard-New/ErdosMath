import Mathlib
import Definitions.Def_Sieve_SelbergBounds_defs
import Theorems.Thm_SelbergSieve_selberg_bound_simple
import Definitions.Def_E5_PositiveMeasure
import Theorems.Thm_Erdos5_eventually_sqrt_mul_log_sq_le
import Theorems.Thm_Erdos5_eventually_le_card_image_primeGap
import Theorems.Thm_Erdos5_eventually_mem_thickening

section
open Filter MeasureTheory Real Set
open scoped Topology

namespace Erdos5

/-- The normalised prime gaps are nonnegative. -/
theorem normalizedGap_nonneg (n : ℕ) : 0 ≤ normalizedGap n :=
  div_nonneg (Nat.cast_nonneg _) (log_natCast_nonneg _)

end Erdos5
end

open Finset Filter Real MeasureTheory
open scoped Topology
open Erdos5
set_option maxHeartbeats 1000000 in
theorem solution {ρ : ℝ} (hρ : 0 < ρ) :
    ENNReal.ofReal (1 / (32 * 1769472 ^ 2)) ≤
      volume (Metric.cthickening (3 * ρ) limitPointsWindow) := by
  classical
  obtain ⟨n₁, hn₁⟩ := eventually_atTop.1 (eventually_mem_thickening hρ)
  have hloglog : Tendsto (fun x : ℕ => log (x : ℝ)) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hb3 := hloglog.eventually (isLittleO_log_id_atTop.bound (c := ρ / 128) (by positivity))
  have hb3' := hloglog.eventually (isLittleO_log_id_atTop.bound (c := 1 / 4) (by norm_num))
  obtain ⟨x, b1, b2, b3, b3', b4, b5⟩ :=
    (eventually_le_card_image_primeGap.and <|
      (eventually_sqrt_mul_log_sq_le (n₁ + 2)).and <| hb3.and <| hb3'.and <|
      (hloglog.eventually_ge_atTop (1 / ρ)).and <| eventually_ge_atTop (2 ^ 64)).exists
  have hx1 : (1 : ℝ) ≤ x := by
    have : 1 ≤ x := le_trans (by norm_num) b5
    exact_mod_cast this
  set L := log (x : ℝ) with hLdef
  have hL16 : 16 ≤ L := by
    have h64 : ((2 : ℝ) ^ 64) ≤ x := by exact_mod_cast b5
    have h1 : log ((2 : ℝ) ^ 64) ≤ L := log_le_log (by positivity) h64
    rw [log_pow] at h1
    have := log_two_gt_d9
    push_cast at h1
    linarith
  have hL0 : 0 < L := by linarith
  have hlogL : 0 ≤ log L := log_nonneg (by linarith)
  simp only [id, norm_of_nonneg hlogL, norm_of_nonneg hL0.le] at b3 b3'
  have hinvL : 1 / L ≤ ρ := by
    rw [div_le_iff₀ hL0]
    rw [div_le_iff₀ hρ] at b4
    linarith [mul_comm L ρ]
  have hr1 : 1 ≤ √(x : ℝ) := one_le_sqrt.2 hx1
  have hlow : (n₁ : ℝ) + 2 ≤ x / L ^ 2 := by
    rw [le_div_iff₀ (by positivity)]
    have h1 : ((n₁ : ℝ) + 2) * L ^ 2 ≤ ((n₁ : ℝ) + 2) * √(x : ℝ) * L ^ 2 := by
      have : (0 : ℝ) ≤ ((n₁ : ℝ) + 2) * L ^ 2 := by positivity
      nlinarith
    linarith
  set E := (goodIndices x).image primeGap with hE
  -- each good gap size gives an interval inside the neighbourhood
  have hsub : ⋃ g ∈ E, Set.Ioc ((g : ℝ) / L) (((g : ℝ) + 1) / L) ⊆
      Metric.cthickening (3 * ρ) limitPointsWindow := by
    intro y hy
    simp only [Set.mem_iUnion, exists_prop] at hy
    obtain ⟨g, hg, hy1, hy2⟩ := hy
    obtain ⟨n, hn, rfl⟩ := mem_image.1 hg
    rw [goodIndices, mem_filter, gapIndices, mem_range] at hn
    obtain ⟨hnK, hnlow, hgap1, hgap2⟩ := hn
    have hn2 : (2 : ℝ) ≤ n := by linarith
    have hnge : n₁ ≤ n := by
      have : (n₁ : ℝ) ≤ n := by linarith
      exact_mod_cast this
    have hnx : (n : ℝ) ≤ x := by
      have h1 : Nat.nth Nat.Prime n < x := Nat.nth_lt_of_lt_count (by omega)
      have h2 : n ≤ Nat.nth Nat.Prime n :=
        (Nat.nth_strictMono Nat.infinite_setOfPred_prime).id_le n
      have : n ≤ x := by omega
      exact_mod_cast this
    have hlogn_le : log (n : ℝ) ≤ L := log_le_log (by linarith) hnx
    have hlogn_ge : L - 2 * log L ≤ log (n : ℝ) := by
      have h1 : log ((x : ℝ) / L ^ 2) ≤ log (n : ℝ) := log_le_log (by positivity) hnlow
      rw [log_div (by linarith) (by positivity), log_pow] at h1
      push_cast at h1
      linarith
    have hlogn_half : L / 2 ≤ log (n : ℝ) := by linarith
    have hlogn0 : 0 < log (n : ℝ) := by linarith
    set t := normalizedGap n with ht
    have htdef : t * log (n : ℝ) = primeGap n := by
      rw [ht, normalizedGap, div_mul_cancel₀ _ hlogn0.ne']
    have htmem : t ∈ Set.Icc (1 / 393216 : ℝ) 64 := by
      constructor
      · rw [ht, normalizedGap, le_div_iff₀ hlogn0]
        have : 1 / 393216 * log (n : ℝ) ≤ 1 / 393216 * L :=
          mul_le_mul_of_nonneg_left hlogn_le (by norm_num)
        linarith
      · rw [ht, normalizedGap, div_le_iff₀ hlogn0]
        linarith
    obtain ⟨k, hk, hkt⟩ := Metric.mem_thickening_iff.1 (hn₁ n hnge htmem)
    -- `g / L` is close to `t = g / log n`
    have hclose : |(primeGap n : ℝ) / L - t| ≤ ρ := by
      have h1 : (primeGap n : ℝ) / L - t = t * (log (n : ℝ) - L) / L := by
        rw [← htdef]; field_simp
      have ht0 : 0 ≤ t := normalizedGap_nonneg n
      rw [h1, abs_le]
      constructor
      · rw [le_div_iff₀ hL0]
        have h2 : t * (2 * log L) ≤ 64 * (2 * log L) :=
          mul_le_mul_of_nonneg_right htmem.2 (by positivity)
        have h3 : t * (L - log (n : ℝ)) ≤ t * (2 * log L) :=
          mul_le_mul_of_nonneg_left (by linarith) ht0
        nlinarith
      · have : t * (log (n : ℝ) - L) / L ≤ 0 :=
          div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos ht0 (by linarith)) hL0.le
        linarith
    have hy3 : |y - (primeGap n : ℝ) / L| ≤ ρ := by
      rw [abs_le]
      constructor
      · linarith
      · have : ((primeGap n : ℝ) + 1) / L = (primeGap n : ℝ) / L + 1 / L := by ring
        linarith
    refine Metric.mem_cthickening_of_dist_le y k (3 * ρ) _ hk ?_
    rw [Real.dist_eq]
    have hkt' : |t - k| < ρ := by rwa [Real.dist_eq] at hkt
    calc |y - k| = |(y - (primeGap n : ℝ) / L) + ((primeGap n : ℝ) / L - t) + (t - k)| := by
          ring_nf
      _ ≤ |y - (primeGap n : ℝ) / L| + |(primeGap n : ℝ) / L - t| + |t - k| := abs_add_three _ _ _
      _ ≤ 3 * ρ := by linarith
  -- the intervals are disjoint and have total length `|E| / L`
  have hdisj : (E : Set ℕ).PairwiseDisjoint
      fun g => Set.Ioc ((g : ℝ) / L) (((g : ℝ) + 1) / L) := by
    intro g _ g' _ hgg
    refine Set.disjoint_left.2 fun y hy hy' => hgg ?_
    have h1 : (g : ℝ) / L < ((g' : ℝ) + 1) / L := lt_of_lt_of_le hy.1 hy'.2
    have h2 : (g' : ℝ) / L < ((g : ℝ) + 1) / L := lt_of_lt_of_le hy'.1 hy.2
    rw [div_lt_div_iff_of_pos_right hL0] at h1 h2
    have h1' : g < g' + 1 := by exact_mod_cast h1
    have h2' : g' < g + 1 := by exact_mod_cast h2
    omega
  have hvol : volume (⋃ g ∈ E, Set.Ioc ((g : ℝ) / L) (((g : ℝ) + 1) / L)) =
      ENNReal.ofReal (#E / L) := by
    rw [measure_biUnion_finset hdisj fun _ _ => measurableSet_Ioc]
    have : ∀ g ∈ E, volume (Set.Ioc ((g : ℝ) / L) (((g : ℝ) + 1) / L)) =
        ENNReal.ofReal (1 / L) := fun g _ => by
      rw [Real.volume_Ioc]; congr 1; ring
    rw [sum_congr rfl this, sum_const, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
      ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
    congr 1; ring
  calc ENNReal.ofReal (1 / (32 * 1769472 ^ 2)) ≤ ENNReal.ofReal (#E / L) := by
        refine ENNReal.ofReal_le_ofReal ?_
        rw [le_div_iff₀ hL0]
        exact b1
    _ = volume (⋃ g ∈ E, Set.Ioc ((g : ℝ) / L) (((g : ℝ) + 1) / L)) := hvol.symm
    _ ≤ _ := measure_mono hsub
