import PrimeGaps.Bounded246
import BoundedGaps.Hypothesis

/-!
# Gaps between primes are at most 246 infinitely often (unconditional)

The Polymath 8b bound `liminf (p_{n+1} − p_n) ≤ 246`, from PrimeGapsLib's
`bombieriVinogradov_implies_frequently_prime_gap_le_246` (Maynard's sieve with Polymath's
enlarged variational problem, `k = 50`, and a numerical certificate) and our proof of the
Bombieri–Vinogradov theorem.
-/

/-- **Polymath 8b (2014)**: `p_{n+1} − p_n ≤ 246` for infinitely many `n`. -/
theorem frequently_prime_gap_le_246 :
    ∃ᶠ m in Filter.atTop, Nat.nth Nat.Prime (m + 1) - Nat.nth Nat.Prime m ≤ 246 :=
  bombieriVinogradov_implies_frequently_prime_gap_le_246 bombieriVinogradov_primeGaps

/-- Beyond any `n₀` there is an `n` with `p_{n+1} ≤ p_n + 246`. -/
theorem nth_prime_gap_le_246 :
    ∀ n₀ : ℕ, ∃ n ≥ n₀, (n + 1).nth Nat.Prime ≤ n.nth Nat.Prime + 246 :=
  bombieriVinogradov_implies_nth_prime_gap_le_246 bombieriVinogradov_primeGaps

/-- Beyond any `n₀` there are primes `p < q ≤ p + 246`. -/
theorem prime_gap_le_246 :
    ∀ n₀ : ℕ, ∃ p q : ℕ, n₀ ≤ p ∧ p < q ∧ p.Prime ∧ q.Prime ∧ q ≤ p + 246 :=
  bombieriVinogradov_implies_prime_gap_le_246 bombieriVinogradov_primeGaps
