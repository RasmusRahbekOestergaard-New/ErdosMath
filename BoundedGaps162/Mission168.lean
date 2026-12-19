import Mathlib

/-!
# Draft statements for a Prove2Me mission on H₁ ≤ 168 (Song–Yue, ePrint 2026/3342)

Only the exact layers: the target, the combinatorial reduction, and the final arithmetic.
The analytic layers are stated in the plan document and are not part of this file.
-/

namespace Gaps168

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

/-! ## Layer A: target -/

theorem prime_gap_le_168 :
    ∀ n₀ : ℕ, ∃ p q : ℕ, n₀ ≤ p ∧ p < q ∧ p.Prime ∧ q.Prime ∧ q ≤ p + 168 := by
  sorry

theorem frequently_nth_prime_gap_le_168 :
    ∃ᶠ m in atTop, Nat.nth Nat.Prime (m + 1) - Nat.nth Nat.Prime m ≤ 168 := by
  sorry

/-! ## Layer B: combinatorial reduction -/

theorem tuple168_card : tuple168.card = 37 := by decide

theorem tuple168_le : ∀ h ∈ tuple168, h ≤ 168 := by decide

theorem tuple168_admissible : Admissible tuple168 := by
  sorry

theorem prime_pair_of_twoPrimeShifts (H : Finset ℕ) (d : ℕ) (hd : ∀ h ∈ H, h ≤ d)
    (h2 : TwoPrimeShifts H) :
    ∀ n₀ : ℕ, ∃ p q : ℕ, n₀ ≤ p ∧ p < q ∧ p.Prime ∧ q.Prime ∧ q ≤ p + d := by
  sorry

theorem frequently_nth_prime_gap_le (d : ℕ)
    (h : ∀ n₀ : ℕ, ∃ p q : ℕ, n₀ ≤ p ∧ p < q ∧ p.Prime ∧ q.Prime ∧ q ≤ p + d) :
    ∃ᶠ m in atTop, Nat.nth Nat.Prime (m + 1) - Nat.nth Nat.Prime m ≤ d := by
  sorry

/-- Lemma 3.703 for the tuple: the open core of the mission. -/
theorem twoPrimeShifts_tuple168 : TwoPrimeShifts tuple168 := by
  sorry

/-! ## Layer E: final arithmetic -/

/-- Lemma 3.2(a). -/
theorem ratio_gt_one_of_loss (d0 p d E F L r : ℝ) (hd0 : 0 < d0) (hd : 0 < d)
    (hpd : d0 * ((1 - r) * E + r * F - 1 - L) ≤ p - d) (hL : L < (1 - r) * E + r * F - 1) :
    1 < p / d := by
  sorry

/-- Lemma 3.2(c). -/
theorem interpolated_score_bound (E F : ℝ) (hE : 0.976524048 ≤ E) (hF : 1.007145979 ≤ F) :
    0.0010215928 ≤ (1 - 4 / 5) * E + 4 / 5 * F - 1 := by
  sorry

/-- The last addition in the proof of Lemma 3.703. -/
theorem score_first_profile (P : ℝ)
    (hP : 0.99839587014872031 + (162211548469867 : ℝ) / 10 ^ 17 ≤ P) : 1 < P := by
  sorry

/-- The last additions in the proof of Lemma 4.1. -/
theorem score_second_profile (m P : ℝ) (hm : 0.73130237437428204 < m)
    (hP : m + ((27201814136048961 : ℝ) - 492322362899518) / 10 ^ 17
      + (203961414044628 : ℝ) / 10 ^ 17 ≤ P) : 1.00043690624622275 < P := by
  sorry

/-- The budget comparison at the end of Lemma 4.1. -/
theorem budget_second_profile (B L : ℝ) (hB : 0.02629533892624188 < B)
    (hL : L < 0.02585843268001914) : L < B * 0.98338465050981 := by
  sorry

end Gaps168
