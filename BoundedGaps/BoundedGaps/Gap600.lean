import PrimeGapsTheory.Endgame.Main
import BoundedGaps.Hypothesis

/-!
# Gaps between primes are at most 600 infinitely often (unconditional)

Maynard's theorem `liminf (p_{n+1} − p_n) ≤ 600`, from PrimeGapsLib's
`bombieriVinogradov_implies_nth_prime_gap_le_600` and our proof of the Bombieri–Vinogradov
theorem.
-/

/-- **Maynard (2015)**: `p_{n+1} − p_n ≤ 600` for infinitely many `n`. -/
theorem frequently_prime_gap_le_600 :
    ∃ᶠ m in Filter.atTop, Nat.nth Nat.Prime (m + 1) - Nat.nth Nat.Prime m ≤ 600 :=
  PrimeGaps.thm_main bombieriVinogradov_primeGaps

/-- Beyond any `n₀` there is an `n` with `p_{n+1} ≤ p_n + 600`. -/
theorem nth_prime_gap_le_600 :
    ∀ n₀ : ℕ, ∃ n ≥ n₀, (n + 1).nth Nat.Prime ≤ n.nth Nat.Prime + 600 :=
  bombieriVinogradov_implies_nth_prime_gap_le_600 bombieriVinogradov_primeGaps

/-- Beyond any `n₀` there are primes `p < q ≤ p + 600`. -/
theorem prime_gap_le_600 :
    ∀ n₀ : ℕ, ∃ p q : ℕ, n₀ ≤ p ∧ p < q ∧ p.Prime ∧ q.Prime ∧ q ≤ p + 600 :=
  bombieriVinogradov_implies_prime_gap_le_600 bombieriVinogradov_primeGaps
