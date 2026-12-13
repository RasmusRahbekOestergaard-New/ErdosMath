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

All four stages are done, so the theorem is proved assuming the prime number theorem with an error term (`threePrimes_of_PNT : PNTStatement → ThreePrimesStatement`). Stage 3b, which proves that hypothesis, is what is left.

| Stage | Content | Status |
|---|---|---|
| 1 | Statement; discrete circle method; Parseval; removing prime powers | Done |
| 2 | Vinogradov's bound for `S(N, α)` when `|α − a/q| ≤ 1/q²` (Vaughan's identity, type I and type II sums) | Done |
| 3 | Major arcs: `S(N, a/q + β) ≈ (μ(q)/φ(q)) T(N, β)` from Siegel–Walfisz and Ramanujan sums | Done, assuming `PNTStatement` |
| 3b | The prime number theorem with an error term, `ψ(x) = x + O(x/(log x)^A)` (`PNTStatement`) | Planned |
| 4 | Minor arcs (Dirichlet approximation, Parseval), singular series `𝔖(N) ≥ 1/2` for odd `N`, and `R(N) ≥ N²/64` | Done, assuming `PNTStatement` |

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

## Stage 4 (proved, assuming `PNTStatement`)

`ThreePrimes/SingularSeries.lean`: `re_singular_ge`. For odd `N` and `P ≥ 256`,

```
Re ∑_{q ≤ P} (μ(q)/φ(q))³ c_q(−N) ≥ 1/2.
```

The summand `f(q) = μ(q) c_q(N)/φ(q)³` is multiplicative, so `∏_{p ≤ P} (1 + f(p))` expands
into `∑_{q ≤ P} f(q)` plus terms with `q > P`. Those are at most `8/√P` in total, since
`|f(q)| ≤ 4 q^{-3/2}`. At primes `f(p) = (1 − p[p ∣ N])/(p − 1)³`, so for odd `N` the product
is at least `2 ∏_{2 ≤ m ≤ P} (1 − 1/m²) ≥ 1`.

`ThreePrimes/CircleShift.lean`: the circle identity and Parseval for the model sum
`T(N, β) = ∑_{n ≤ N} e(nβ)` at the shifted points `j/M − θ`. These are
`∑_{j<M} T³ e(−N(j/M − θ)) = M K₃(N)`, where `K₃(N) ≥ ⌊N/3⌋²` counts the ways of writing
`N = a + b + c`, and `∑_{j<M} |T|² = MN`.

`ThreePrimes/Arcs.lean`: the major arc around `a/q` (`q ≤ P`) is
`{j < M : ‖j/M − a/q‖ ≤ L/N}`. The arcs are disjoint when `2LP² < N` (`arcs_disjoint`). On the
minor arcs, Dirichlet's theorem gives `a/q` with `P < q ≤ N/L` and `|j/M − a/q| ≤ 1/q²`
(`minor_approx`).

`ThreePrimes/Assembly.lean`: `M_R_ge`, the circle method with the arc estimates as
hypotheses. If `|S| ≤ S_max` on the minor arcs and `|S − (μ(q)/φ(q)) T| ≤ δ` on the major arcs,
then

```
M R(N) ≥ M K₃(N) Re 𝔖_P(N) − S_max M ∑Λ² − P² (3/2) δ (M ∑Λ² + MN) − P² (N/2L) MN.
```

`ThreePrimes/Conditional.lean`: fix `λ = 1 + log 2N`, `P = ⌊λ¹²⌋`, `L = P³`, `U = V = P²` and
`M = 2N + 1`. Vinogradov's bound gives `S_max = 173 λ³ N/√P` (`norm_S_minor_le`), and stage 3
with `A = 80` gives `δ = P(CN/(log N)⁸⁰)(1 + 2πL) + P log N`. Each error term is then at most
`MN²/192`, while the main term is at least `MN²/32`. So `R(N) ≥ N²/64` for large odd `N`
(`R_lower_of_PNT`), and `threePrimes_of_PNT` follows from stage 1.

```lean
theorem threePrimes_of_PNT (hPNT : PNTStatement) : ThreePrimesStatement
```

`#print axioms threePrimes_of_PNT` gives `[propext, Classical.choice, Quot.sound]`.

## Building

```
MATHLIB_CACHE_GET_URL=https://cache.mathlib.org/mathlib4-master lake exe cache get
lake build
```

The build compiles the Elliott–Halberstam folder as a dependency.
