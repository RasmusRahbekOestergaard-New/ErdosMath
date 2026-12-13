# Vinogradov's three-primes theorem

Not an Erdős problem. The goal is a self-contained Lean proof of Vinogradov's theorem (1937):
every sufficiently large odd number is a sum of three primes.

```lean
def ThreePrimesStatement : Prop :=
  ∃ N₀ : ℕ, ∀ N ≥ N₀, Odd N → ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ p + q + r = N
```

The proof is the classical one, with an ineffective `N₀`. It builds on the
[Elliott–Halberstam](../ElliottHalberstam) folder, where Siegel's theorem, the Siegel–Walfisz
theorem and Vaughan's identity are already proved unconditionally. It uses no numerical
verification and no hypotheses.

Charlie Reams' [calr3/ternary-goldbach](https://github.com/calr3/ternary-goldbach) (November
2026) formalises Helfgott's full ternary Goldbach theorem (every odd n > 5) along Helfgott's
explicit route. It is reported to rely on two outside numerical verifications. This folder takes
the older, ineffective route instead, so that the result depends on nothing outside Lean.

## Status

Stage 1 of 4 is done.

| Stage | Content | Status |
|---|---|---|
| 1 | Statement; discrete circle method; Parseval; removing prime powers | Done |
| 2 | Minor arcs: `|S(N, α)| ≪ (N/√q + N^{4/5} + √(Nq)) (log N)^4` when `|α − a/q| ≤ 1/q²` (Vaughan's identity, Type I/II sums, Dirichlet approximation) | Planned |
| 3 | Major arcs: `S(N, a/q + β)` from Siegel–Walfisz and Ramanujan sums, for `q ≤ (log N)^B` | Planned |
| 4 | Singular series `𝔖(N) ≫ 1` for odd `N`, and `R(N) ≥ c N²` | Planned |

## Stage 1 (proved)

`ThreePrimes/CircleMethod.lean`. With `e(x) = exp(2πix)`, `S(N, α) = ∑_{n ≤ N} Λ(n) e(nα)` and
`R(N) = ∑_{a+b+c=N} Λ(a)Λ(b)Λ(c)`, the circle method is done on the `M`-th roots of unity
rather than by integrating over `[0, 1]`. This keeps every step finite.

- `sum_e_int_mul_div`: `∑_{j<M} e(kj/M)` is `M` if `M ∣ k` and `0` otherwise.
- `circle_identity`: `M · R(N) = ∑_{j<M} S(N, j/M)³ e(−Nj/M)` for `M > 2N`.
- `parseval`: `∑_{j<M} |S(N, j/M)|² = M ∑_{n≤N} Λ(n)²` for `M > N`.

`ThreePrimes/Reduction.lean`.

- `card_properPrimePow_le`: at most `√N · log₂ N` prime powers `p^k ≤ N` with `k ≥ 2`.
- `R_le_of_no_prime_triple`: if `N` is not a sum of three primes then
  `R(N) ≤ 3 √N log₂N · N · (log N)³`.
- `threePrimes_of_R_lower`: if `R(N) ≥ c N²` for all large odd `N`, then `ThreePrimesStatement`.

So the remaining stages need only prove `R(N) ≥ c N²` for large odd `N`.

## Plan for stages 2–4

Take `M = 2N + 1`, `P = (log N)^B` and split the `j < M` into major arcs (`j/M` within `P/N`
of some `a/q` with `q ≤ P`) and minor arcs (the rest).

- **Minor arcs.** By Dirichlet, each minor `j/M` has `|j/M − a/q| ≤ 1/(qQ)` with
  `P < q ≤ Q = N/P`. Vinogradov's bound then gives `|S| ≪ N (log N)^4 / √P`, and with Parseval
  `∑_minor |S|³ ≤ max|S| · M ∑ Λ² ≪ M N² (log N)^{5 − B/2}`, which is `o(M N²)` for `B > 10`.
  The bilinear decomposition comes from `vaughan_identity` in the Elliott–Halberstam folder.
- **Major arcs.** For `(a, q) = 1`, `S(N, a/q) = (μ(q)/φ(q)) ψ(N) + O(N/(log N)^A)` by
  Siegel–Walfisz and `∑_{b mod q, (b,q)=1} e(ab/q) = μ(q)`, and partial summation extends this to
  `|β| ≤ P/N`. Summing the main terms over the major arcs gives `𝔖(N) N² / 2 + o(N²)` times `M`.
- **Singular series.** `𝔖(N) = ∏_{p ∣ N} (1 − 1/(p−1)²) ∏_{p ∤ N} (1 + 1/(p−1)³)`, which is at
  least `∏_p (1 − 1/(p−1)²)` restricted to odd `p` for odd `N`, a positive constant.

## Building

```
MATHLIB_CACHE_GET_URL=https://cache.mathlib.org/mathlib4-master lake exe cache get
lake build
```

The build compiles the Elliott–Halberstam folder as a dependency.
