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

Stages 1 and 2 of 4 are done, and stage 3 is done apart from the prime number theorem with an error term, which is stated as a hypothesis for now.

| Stage | Content | Status |
|---|---|---|
| 1 | Statement; discrete circle method; Parseval; removing prime powers | Done |
| 2 | Vinogradov's bound for `S(N, α)` when `|α − a/q| ≤ 1/q²` (Vaughan's identity, type I and type II sums) | Done |
| 3 | Major arcs: `S(N, a/q + β) ≈ (μ(q)/φ(q)) T(N, β)` from Siegel–Walfisz and Ramanujan sums | Done, assuming `PNTStatement` |
| 3b | The prime number theorem with an error term, `ψ(x) = x + O(x/(log x)^A)` (`PNTStatement`) | Planned |
| 4 | Minor arcs (Dirichlet approximation, Parseval), singular series `𝔖(N) ≫ 1` for odd `N`, and `R(N) ≥ c N²` | Planned |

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

## Stage 2 (proved)

Write `‖x‖` for the distance from `x` to the nearest integer, and assume `|α − a/q| ≤ 1/q²` with
`(a, q) = 1` and `q ≥ 2`.

`ThreePrimes/Spacing.lean`: the basic lemma.

- `sum_min_spaced_le`: if points are `δ`-separated mod 1, then
  `∑ min(Y, 1/‖x_r‖) ≤ 2Y + (2/δ)(1 + log(1/δ))`.
- `le_distInt_mul`: `‖αd‖ ≥ 1/(2q)` for `0 < |d| ≤ q/2`.
- `sum_min_Ioc_le`: `∑_{A < h ≤ A+K} min(Y, 1/‖αh‖) ≤ (4K/q + 1)(2Y + 4q(1 + log 2q))`.

`ThreePrimes/ExpSums.lean`: geometric sums `|∑_{a<n≤b} e(nβ)| ≤ min(b − a, 1/(2‖β‖))`, the
same with weights `log n`, the bilinear form of a Dirichlet convolution
(`sum_conv_mul_weight`), and the type I bound `sum_typeI_le`.

`ThreePrimes/TypeII.lean`: Davenport's type II bound `typeII_sq_le`. Cauchy–Schwarz, then
expanding the square reduces it to the basic lemma.

`ThreePrimes/Vinogradov.lean`: `norm_S_le`. For any `1 ≤ U, V` with `UV ≤ N`,

```
|S(N, α)| ≤ V log N + 4 log(N+1) TI(U) + log(N+1) TI(UV) + (log₂N + 1) log N √(N W)
TI(U) = (4U/q + 1) · 4q(1 + log 2q) + 4q + (8N/q)(1 + log U)
W     = 8N/q + 16N(1 + log 2q)/U + 2N/V + 4q(1 + log 2q)
```

It is proved from `vaughan_identity` in the Elliott–Halberstam folder. The type II part is split
dyadically, with blocks where `N/m ≤ V` vanishing. With `U = V = N^{2/5}` this is the classical
`|S(N, α)| ≪ (N/√q + N^{4/5} + √(Nq)) (log N)^3`.

## Stage 3 (proved, assuming `PNTStatement`)

`ThreePrimes/Ramanujan.lean`: `c_q(n) = ∑_{(b,q)=1} e(nb/q)` satisfies
`c_q(n) = ∑_{d ∣ q, d ∣ n} d μ(q/d)` (`ram_eq_sum_divisors`). In particular `c_q(a) = μ(q)` for
`(a, q) = 1`.

`ThreePrimes/MajorArcs.lean`: `norm_S_sub_major_le`. With `T(N, β) = ∑_{n ≤ N} e(nβ)`, if
`|ψ(m; q, b) − m/φ(q)| ≤ E` for `m ≤ N` and `(b, q) = 1`, then for `(a, q) = 1`

```
|S(N, a/q + β) − (μ(q)/φ(q)) T(N, β)| ≤ φ(q) E (1 + 2π|β|N) + q log N.
```

`ThreePrimes/PsiBounds.lean`: our Siegel–Walfisz theorem compares `ψ(x; q, b)` with
`ψ(x)/φ(q)`. To compare with `x/φ(q)` we also need the prime number theorem with an error term:

```lean
def PNTStatement : Prop :=
  ∀ A : ℝ, 0 < A → ∃ C > 0, ∀ x : ℝ, 2 < x → |Chebyshev.psi x - x| ≤ C * x / Real.log x ^ A
```

Neither Mathlib nor the Elliott–Halberstam folder has this, because the latter's Siegel–Walfisz
covers only non-principal characters. Assuming it, `exists_norm_S_sub_major_le` gives
`E = C N/(log N)^A` for any `A`. Stage 3b will prove `PNTStatement` with the same Perron method.

## Plan for stage 4

Take `M = 2N + 1`, `P = (log N)^B` and split the `j < M` into major arcs (`j/M` within `P/N`
of some `a/q` with `q ≤ P`) and minor arcs (the rest).

- **Minor arcs.** By Dirichlet, each minor `j/M` has `|j/M − a/q| ≤ 1/(qQ)` with
  `P < q ≤ Q = N/P`. Vinogradov's bound then gives `|S| ≪ N (log N)^4 / √P`, and with Parseval
  `∑_minor |S|³ ≤ max|S| · M ∑ Λ² ≪ M N² (log N)^{5 − B/2}`, which is `o(M N²)` for `B > 10`.
  The bound on `|S|` is `norm_S_le` from stage 2.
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
