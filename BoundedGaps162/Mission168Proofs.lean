import Mathlib

/-!
# Draft statements for a Prove2Me mission on H₁ ≤ 168 (Song–Yue, ePrint 2026/3342)

Only the exact layers: the target, the combinatorial reduction, and the final arithmetic.
The analytic layers are stated in the plan document and are not part of this file.
-/

namespace Gaps168P

open Finset Filter

/-- A finite set of shifts is admissible if for every prime `p` it misses a residue class. -/
def Admissible (H : Finset ℕ) : Prop :=
  ∀ p : ℕ, p.Prime → ∃ a < p, ∀ h ∈ H, h % p ≠ a

/-- The 37 shifts of Theorem 3.704. -/
def tuple168 : Finset ℕ :=
  {0, 2, 6, 8, 12, 18, 20, 26, 30, 32, 36, 42, 48, 50, 56, 62, 68, 72, 78, 86, 90, 96, 98, 102,
    110, 116, 120, 128, 132, 138, 140, 146, 152, 156, 158, 162, 168}

/-- Number of `h ∈ H` with `n + h` prime. -/
def primeCount (H : Finset ℕ) (n : ℕ) : ℕ := (H.filter fun h => (n + h).Prime).card

/-- Lemma 3.703, in the form used: for every large `x` some `n ∈ [x, 2x)` has two prime shifts. -/
def TwoPrimeShifts (H : Finset ℕ) : Prop :=
  ∀ᶠ x in atTop, ∃ n, x ≤ n ∧ n < 2 * x ∧ 2 ≤ primeCount H n

/-! ## Layer B: combinatorial reduction -/

theorem tuple168_card : tuple168.card = 37 := by decide

theorem tuple168_le : ∀ h ∈ tuple168, h ≤ 168 := by decide

theorem tuple168_admissible : Admissible tuple168 := by
  intro p hp
  by_cases hlarge : 37 < p
  · have hlt : (tuple168.image (· % p)).card < (Finset.range p).card := by
      rw [Finset.card_range]
      exact lt_of_le_of_lt Finset.card_image_le (by rw [tuple168_card]; exact hlarge)
    obtain ⟨a, ha, hna⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
    exact ⟨a, Finset.mem_range.mp ha, fun h hh hEq => hna (Finset.mem_image.mpr ⟨h, hh, hEq⟩)⟩
  · have h2 := hp.two_le
    interval_cases p <;> first | (exfalso; revert hp; decide) | decide

theorem prime_pair_of_twoPrimeShifts (H : Finset ℕ) (d : ℕ) (hd : ∀ h ∈ H, h ≤ d)
    (h2 : TwoPrimeShifts H) :
    ∀ n₀ : ℕ, ∃ p q : ℕ, n₀ ≤ p ∧ p < q ∧ p.Prime ∧ q.Prime ∧ q ≤ p + d := by
  intro n₀
  obtain ⟨x, hx, hxn0⟩ := (h2.and (eventually_ge_atTop n₀)).exists
  obtain ⟨n, hxn, -, hc⟩ := hx
  have hcard : 1 < (H.filter fun h => (n + h).Prime).card := hc
  obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp hcard
  rw [Finset.mem_filter] at ha hb
  rcases lt_or_gt_of_ne hab with h | h
  · exact ⟨n + a, n + b, by omega, by omega, ha.2, hb.2, by have := hd b hb.1; omega⟩
  · exact ⟨n + b, n + a, by omega, by omega, hb.2, ha.2, by have := hd a ha.1; omega⟩

theorem frequently_nth_prime_gap_le (d : ℕ)
    (h : ∀ n₀ : ℕ, ∃ p q : ℕ, n₀ ≤ p ∧ p < q ∧ p.Prime ∧ q.Prime ∧ q ≤ p + d) :
    ∃ᶠ m in atTop, Nat.nth Nat.Prime (m + 1) - Nat.nth Nat.Prime m ≤ d := by
  rw [Filter.frequently_atTop]
  intro M
  obtain ⟨p, q, hp0, hpq, hp, hq, hqd⟩ := h (Nat.nth Nat.Prime M)
  refine ⟨Nat.count Nat.Prime p, ?_, ?_⟩
  · have hM : Nat.count Nat.Prime (Nat.nth Nat.Prime M) = M :=
      Nat.count_nth_of_infinite Nat.infinite_setOfPred_prime M
    calc M = Nat.count Nat.Prime (Nat.nth Nat.Prime M) := hM.symm
      _ ≤ Nat.count Nat.Prime p := Nat.count_monotone _ hp0
  · have hnp : Nat.nth Nat.Prime (Nat.count Nat.Prime p) = p := Nat.nth_count hp
    have hnq : Nat.nth Nat.Prime (Nat.count Nat.Prime q) = q := Nat.nth_count hq
    have hlt : Nat.count Nat.Prime p < Nat.count Nat.Prime q := Nat.count_strict_mono hp hpq
    have hle : Nat.nth Nat.Prime (Nat.count Nat.Prime p + 1) ≤ q := by
      rw [← hnq]
      exact Nat.nth_monotone Nat.infinite_setOfPred_prime hlt
    rw [hnp]
    omega

/-- Lemma 3.703 for the tuple: the open core of the mission. -/
theorem twoPrimeShifts_tuple168 : TwoPrimeShifts tuple168 := by
  sorry

/-! ## Layer E: final arithmetic -/

/-- Lemma 3.2(a). -/
theorem ratio_gt_one_of_loss (d0 p d E F L r : ℝ) (hd0 : 0 < d0) (hd : 0 < d)
    (hpd : d0 * ((1 - r) * E + r * F - 1 - L) ≤ p - d) (hL : L < (1 - r) * E + r * F - 1) :
    1 < p / d := by
  rw [one_lt_div hd]
  nlinarith

/-- Lemma 3.2(c). -/
theorem interpolated_score_bound (E F : ℝ) (hE : 0.976524048 ≤ E) (hF : 1.007145979 ≤ F) :
    0.0010215928 ≤ (1 - 4 / 5) * E + 4 / 5 * F - 1 := by
  norm_num; linarith

/-- The last addition in the proof of Lemma 3.703. -/
theorem score_first_profile (P : ℝ)
    (hP : 0.99839587014872031 + (162211548469867 : ℝ) / 10 ^ 17 ≤ P) : 1 < P := by
  norm_num at hP; linarith

/-- The last additions in the proof of Lemma 4.1. -/
theorem score_second_profile (m P : ℝ) (hm : 0.73130237437428204 < m)
    (hP : m + ((27201814136048961 : ℝ) - 492322362899518) / 10 ^ 17
      + (203961414044628 : ℝ) / 10 ^ 17 ≤ P) : 1.00043690624622275 < P := by
  norm_num at hP ⊢; linarith

/-- The budget comparison at the end of Lemma 4.1. -/
theorem budget_second_profile (B L : ℝ) (hB : 0.02629533892624188 < B)
    (hL : L < 0.02585843268001914) : L < B * 0.98338465050981 := by
  nlinarith

/-! ## Layer A: target -/

theorem prime_gap_le_168 :
    ∀ n₀ : ℕ, ∃ p q : ℕ, n₀ ≤ p ∧ p < q ∧ p.Prime ∧ q.Prime ∧ q ≤ p + 168 := by
  exact prime_pair_of_twoPrimeShifts _ _ tuple168_le twoPrimeShifts_tuple168

theorem frequently_nth_prime_gap_le_168 :
    ∃ᶠ m in atTop, Nat.nth Nat.Prime (m + 1) - Nat.nth Nat.Prime m ≤ 168 := by
  exact frequently_nth_prime_gap_le 168 prime_gap_le_168

end Gaps168P
