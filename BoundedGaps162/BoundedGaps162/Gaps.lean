import BoundedGaps162.Tuple
import BoundedGaps162.OneHit

/-!
# From one-hit positivity to prime gaps of at most 162

`OneHitPositivity H` says that beyond every bound there is a finite set of integers and functions
`w, D, Hf` satisfying the hypotheses of the one-hit criterion for the shifts `H`. For
`H = tuple162` this is the **unproved analytic input**: it is what the sieve construction of
Glazer's manuscript, run with 36 positions and without the rows that use the hybrid large sieve,
is meant to supply, given that manuscript's distribution estimates and the numerical ledger
recorded in `BoundedGapsResearch`. Nothing in this file proves it.

Given that hypothesis we prove, with no further assumptions, that there are infinitely many pairs
of primes at distance at most 162, and that consecutive primes differ by at most 162 infinitely
often.
-/

namespace BoundedGaps162

open Finset Filter

/-- The analytic hypothesis, stated for an arbitrary finite set of shifts. -/
def OneHitPositivity (H : Finset ℕ) : Prop :=
  ∀ N : ℕ, ∃ (s : Finset ℕ) (w D Hf : ℕ → ℝ),
    (∀ n ∈ s, N ≤ n) ∧ (∀ n ∈ s, 0 ≤ w n) ∧ (∀ n ∈ s, 0 ≤ D n) ∧ (∀ n ∈ s, Hf n ≤ D n) ∧
      0 < ∑ n ∈ s, w n * ((primeCount H n : ℝ) * Hf n - D n)

/-- Two primes among `n + h`, `h ∈ H`, when `primeCount H n ≥ 2`. -/
theorem exists_two_primes_of_two_le_primeCount (H : Finset ℕ) (n : ℕ) (h2 : 2 ≤ primeCount H n) :
    ∃ a ∈ H, ∃ b ∈ H, a < b ∧ (n + a).Prime ∧ (n + b).Prime := by
  have hcard : 1 < (H.filter fun h => (n + h).Prime).card := h2
  obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp hcard
  rw [Finset.mem_filter] at ha hb
  rcases lt_or_gt_of_ne hab with h | h
  · exact ⟨a, ha.1, b, hb.1, h, ha.2, hb.2⟩
  · exact ⟨b, hb.1, a, ha.1, h, hb.2, ha.2⟩

/-- One-hit positivity for a set of shifts bounded by `d` gives infinitely many pairs of primes at
distance at most `d`. -/
theorem prime_pair_of_oneHitPositivity (H : Finset ℕ) (d : ℕ) (hd : ∀ h ∈ H, h ≤ d)
    (hpos : OneHitPositivity H) :
    ∀ n₀ : ℕ, ∃ p q : ℕ, n₀ ≤ p ∧ p < q ∧ p.Prime ∧ q.Prime ∧ q ≤ p + d := by
  intro n₀
  obtain ⟨s, w, D, Hf, hN, hw, hD, hDH, hsum⟩ := hpos n₀
  obtain ⟨n, hn, h2⟩ := exists_two_le_primeCount_of_oneHit H s w D Hf hw hD hDH hsum
  obtain ⟨a, _, b, hb, hab, hpa, hpb⟩ := exists_two_primes_of_two_le_primeCount H n h2
  have hbd := hd b hb
  have hn0 := hN n hn
  exact ⟨n + a, n + b, by omega, by omega, hpa, hpb, by omega⟩

/-- Infinitely many prime pairs at distance at most `d` give consecutive primes at distance at
most `d` infinitely often. -/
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

/-- **Conditional theorem.** If one-hit positivity holds for the 36-tuple `tuple162`, then there
are infinitely many pairs of primes at distance at most 162. -/
theorem prime_gap_le_162_of_oneHitPositivity (hpos : OneHitPositivity tuple162) :
    ∀ n₀ : ℕ, ∃ p q : ℕ, n₀ ≤ p ∧ p < q ∧ p.Prime ∧ q.Prime ∧ q ≤ p + 162 :=
  prime_pair_of_oneHitPositivity tuple162 162 tuple162_le hpos

/-- **Conditional theorem.** If one-hit positivity holds for `tuple162`, then consecutive primes
differ by at most 162 infinitely often. -/
theorem frequently_nth_prime_gap_le_162_of_oneHitPositivity (hpos : OneHitPositivity tuple162) :
    ∃ᶠ m in atTop, Nat.nth Nat.Prime (m + 1) - Nat.nth Nat.Prime m ≤ 162 :=
  frequently_nth_prime_gap_le 162 (prime_gap_le_162_of_oneHitPositivity hpos)

/-- The final arithmetic of the numerical ledger recorded in `BoundedGapsResearch` (README §8i):
the three certified bounds give a positive total. The quantities `P`, `Q`, `m` are **not** defined
in Lean; this lemma only checks the last addition. -/
theorem ledger_total_pos (P Q m : ℝ) (hP : -0.0038326003 ≤ P) (hQ : 0.0095258029 ≤ Q)
    (hm : m ≤ 0.0004738743) : 0.0052193283 ≤ P + Q - m := by
  norm_num at hP hQ hm ⊢
  linarith

end BoundedGaps162
