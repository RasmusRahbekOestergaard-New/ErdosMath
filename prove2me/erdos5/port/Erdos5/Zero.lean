import Erdos5.Defs
import Theorems.Thm_BoundedPrimeGap_bounded_prime_gap_246_v2

/-!
# `0` is a limit point of the normalised prime gaps

Goldston, Pintz and Yıldırım (2009) proved `liminf (p (n+1) - p n) / log n = 0`.  Here this is
deduced from the much stronger bounded gaps theorem `p (n+1) - p n ≤ 246` infinitely often
(Zhang, Maynard, Polymath 8b), which is proved in Lean in `../BoundedGaps` (AxiomMath's
PrimeGapsLib for the sieve, and this repository's Bombieri–Vinogradov theorem).
-/

open Filter Real
open scoped Topology

namespace Erdos5

/-- Bounded gaps in the form used below: `p_{n+1} − p_n ≤ 246` for infinitely many `n`.  This
is deduced from the Prove2Me theorem `BoundedPrimeGap.bounded_prime_gap_246_v2` (infinitely many
primes `p` have a prime in `(p, p + 246]`). -/
theorem frequently_prime_gap_le_246 :
    ∃ᶠ m in Filter.atTop, Nat.nth Nat.Prime (m + 1) - Nat.nth Nat.Prime m ≤ 246 := by
  rw [Filter.frequently_atTop]
  intro N
  obtain ⟨p, ⟨hp, q, hq, hpq, hqp⟩, hpN⟩ :=
    BoundedPrimeGap.bounded_prime_gap_246_v2.exists_gt (Nat.nth Nat.Prime N)
  have hmono : Monotone (Nat.nth Nat.Prime) := (Nat.nth_strictMono Nat.infinite_setOf_prime).monotone
  have hcp : Nat.nth Nat.Prime (Nat.count Nat.Prime p) = p := Nat.nth_count hp
  have hcq : Nat.nth Nat.Prime (Nat.count Nat.Prime q) = q := Nat.nth_count hq
  refine ⟨Nat.count Nat.Prime p, ?_, ?_⟩
  · by_contra h
    have := hmono (not_le.mp h).le
    rw [hcp] at this
    omega
  · have h1 : Nat.count Nat.Prime p + 1 ≤ Nat.count Nat.Prime q := by
      rw [← Nat.count_succ_eq_succ_count_iff.mpr hp]
      exact Nat.count_monotone _ hpq
    have h2 := hmono h1
    rw [hcq] at h2
    rw [hcp]
    omega

/-- For every `ε > 0` there are infinitely many `n` with `(p (n+1) - p n) / log n < ε`. -/
theorem frequently_normalizedGap_lt {ε : ℝ} (hε : 0 < ε) :
    ∃ᶠ n in atTop, normalizedGap n < ε := by
  have hlog : ∀ᶠ n : ℕ in atTop, 246 / ε < log (n : ℝ) :=
    (tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_gt_atTop _
  refine (frequently_prime_gap_le_246.and_eventually hlog).mono fun n ⟨hn, hn'⟩ => ?_
  have hpos : 0 < log (n : ℝ) := lt_trans (by positivity) hn'
  have hgap : (primeGap n : ℝ) ≤ 246 := by exact_mod_cast hn
  rw [normalizedGap, div_lt_iff₀ hpos]
  rw [div_lt_iff₀ hε] at hn'
  linarith [mul_comm ε (log (n : ℝ))]

/-- **`0 ∈ S`** (`erdos_5.variants.goldston_pintz_yildirim` of formal-conjectures). -/
theorem zero_mem_limitPointSet : (0 : ℝ) ∈ limitPointSet := by
  rw [mem_limitPointSet_iff_frequently]
  intro ε hε
  refine (frequently_normalizedGap_lt hε).mono fun n hn => ?_
  rwa [sub_zero, abs_of_nonneg (normalizedGap_nonneg n)]

/-- Sequence form: there is a strictly increasing sequence of indices along which the
normalised prime gaps tend to `0`. -/
theorem exists_seq_tendsto_zero :
    ∃ n : ℕ → ℕ, StrictMono n ∧ Tendsto (fun i => normalizedGap (n i)) atTop (𝓝 0) :=
  (mem_limitPointSet_iff 0).1 zero_mem_limitPointSet

end Erdos5
