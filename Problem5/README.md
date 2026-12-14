# Erdős Problem 5: limit points of normalised prime gaps

Erdős Problem 5 ([erdosproblems.com/5](https://www.erdosproblems.com/5)): let p_n be the n-th
prime and let S be the set of limit points of (p_{n+1} − p_n)/log n. Is S = [0, ∞]? Equivalently,
is there for every C ≥ 0 a sequence n_i with (p_{n_i+1} − p_{n_i})/log n_i → C? **The problem is
open**, and nothing here settles it.

This folder is a Lean formalisation of the statement and of the classical partial results up to
the Erdős–Ricci theorem (S has positive Lebesgue measure). All of them are **known theorems**;
there is no new mathematics here. What is new is that they are
machine-checked, on top of the exact definitions of the formal-conjectures statement, with no
`sorry` and only the standard axioms.

## What is proved (`Erdos5/`)

Here `primeGap n = p_{n+1} − p_n` (0-indexed, as in formal-conjectures),
`normalizedGap n = primeGap n / log n`, and
`limitPointSet = {x : ℝ | MapClusterPt x atTop normalizedGap}` is the finite part of S.

| Result | Lean | Due to |
|---|---|---|
| 0 ∈ S | `Erdos5.zero_mem_limitPointSet : (0 : ℝ) ∈ limitPointSet` | Goldston–Pintz–Yıldırım 2009 (here from the stronger bounded gaps theorem of Zhang, Maynard and Polymath 8b) |
| ∞ ∈ S | `Erdos5.inftyMem : ∃ n : ℕ → ℕ, StrictMono n ∧ Tendsto (fun i => normalizedGap (n i)) atTop atTop` | Westzynthius 1931 |
| S has positive Lebesgue measure | `Erdos5.volume_limitPointSet_pos : 0 < volume limitPointSet`, and explicitly `Erdos5.ofReal_le_volume_limitPointSet_inter : ENNReal.ofReal (1 / (32 * 1769472 ^ 2)) ≤ volume (limitPointSet ∩ Set.Icc (1 / 393216 : ℝ) 64)` | Erdős 1955, Ricci 1956 |
| S contains a number that is neither 0 nor ∞ | `Erdos5.exists_mem_limitPointSet_Icc : ∃ c ∈ limitPointSet, 1 / 98304 ≤ c ∧ c ≤ 16` | first half of the same argument |
| Many distinct gap sizes | `Erdos5.eventually_le_card_image_primeGap`: for large x, the gaps p_{n+1} − p_n below x with n ≥ x/log² x and size in (log x/393216, 32 log x] take at least log x/(32 · 1769472²) distinct values | the combinatorial core of Erdős–Ricci |
| Prime pairs | `Erdos5.card_prime_pairs_le_explicit`: for x ≥ 2⁶⁴ and g ≥ 1, #{n < x : n and n + g prime} ≤ 1 + 2√x + 4096 · ∏_{p ∣ g} (1 − 1/p)⁻¹ · x / log² x | Brun 1920, Selberg 1947 (constant not optimised) |
| S is closed; the sequence form, the set form S = [0, ∞) and the density form of the problem are equivalent | `isClosed_limitPointSet`, `conjecture_iff_conjectureSet`, `dense_iff_conjectureSet` | Weisenberg's remark on the problem page; these short lemmas are in formal-conjectures |

Further statements proved on the way, each of some independent use:

```lean
-- Westzynthius, quantitative form
theorem frequently_le_normalizedGap (A : ℝ) : ∃ᶠ n in atTop, A ≤ normalizedGap n
-- infinitely many normalised gaps in a fixed compact interval away from 0
theorem frequently_normalizedGap_mem_Icc :
    ∃ᶠ n in atTop, normalizedGap n ∈ Set.Icc (1 / 98304 : ℝ) 16
-- Selberg's sieve for the pair n, n + d (d even, V⁴ ≤ Y)
theorem card_prime_pairs_le (d x Y : ℕ) (hd : Even d) (hY : 1 ≤ Y) (hd0 : d ≠ 0) (V : ℕ)
    (hV : 1 ≤ V) (hVY : (V * V) ^ 2 ≤ Y) :
    ((#{n ∈ range x | n.Prime ∧ (n + d).Prime} : ℕ) : ℝ) ≤
      Y + 1 + Y ^ 4 +
        x * (∏ p ∈ d.primeFactors, (1 - 1 / (p : ℝ))⁻¹) / (∑ a ∈ Icc 1 V, 1 / (a : ℝ)) ^ 2
-- the first and second moments of d/φ(d)
theorem sum_prod_primeFactors_inv_le (D : ℕ) :
    ∑ d ∈ Icc 1 D, ∏ p ∈ d.primeFactors, (1 - 1 / (p : ℝ))⁻¹ ≤ 3 * D
theorem sum_sq_prod_primeFactors_inv_le (D : ℕ) :
    ∑ d ∈ Icc 1 D, (∏ p ∈ d.primeFactors, (1 - 1 / (p : ℝ))⁻¹) ^ 2 ≤ 729 * D
```

The numerical constants (1/98304, 16, 4096, 1/393216, 64, 1/(32 · 1769472²) ≈ 10⁻¹⁴) come out of
the proof as written, with no attempt to optimise them. They are far weaker than the literature:
Merikoski shows that S ∩ [0, T] has measure at least T/3 for every T, and S is believed to be
all of [0, ∞).

### Files

| File | Contents |
|---|---|
| `Defs.lean` | `primeGap`, `normalizedGap`, `limitPointSet`, the problem (`Conjecture`, `ConjectureSet`, `InftyMem`), closedness and the equivalences. Definitions and statements copied from formal-conjectures |
| `Zero.lean` | 0 ∈ S, from `frequently_prime_gap_le_246` in [`../BoundedGaps`](../BoundedGaps) |
| `Covering.lean` | The Erdős–Rankin covering: for fixed C and large y, residue classes a_p mod p for the primes p ≤ 16y that cover [1, Cy]; the Chinese remainder theorem then gives Cy consecutive composites below (16y + 1)·(16y)# |
| `Westzynthius.lean` | ∞ ∈ S. Uses only Mathlib: Chebyshev's bounds for π, the divergence of ∑ 1/p, and primorial ≤ 4ⁿ. No prime number theorem |
| `Residues.lean` | #{n < x : m ∣ n(n + d)} = ρ(m)x/m + O(ρ(m)) for squarefree m, by induction on the primes of m with the Chinese remainder theorem |
| `Rho.lean` | The completely multiplicative ρ_d (ρ(p) = 1 if p ∣ d, else 2); it dominates the number of divisors coprime to d |
| `Averages.lean` | ∑_{b ≤ V, (b, d) = 1} 1/b ≥ (φ(d)/d) ∑_{b ≤ V} 1/b, and the average of d/φ(d) |
| `TwinSieve.lean` | Selberg's sieve applied to n(n + d): the bound for prime pairs, uniform in d |
| `PositiveLimitPoint.lean` | The counting argument: a positive proportion of the gaps below x lies in [ε log x, 8 log x], hence a limit point in [1/98304, 16] |
| `SecondMoment.lean` | ∑_{d ≤ D} (d/φ(d))² ≤ 729 D |
| `DistinctGaps.lean` | At least x/(8 log x) "good" gaps below x, and they take ≥ c log x distinct values (Cauchy–Schwarz with the second moment) |
| `PositiveMeasure.lean` | The measure-theoretic step: every closed neighbourhood of S ∩ [ε, 64] has measure ≥ c, hence so has S ∩ [ε, 64] |
| `FormalConjectures.lean` | The three solved variants `erdos_5.variants.westzynthius`, `.goldston_pintz_yildirim`, `.erdos_ricci`, with the statements copied verbatim from formal-conjectures, proved |

### How the proofs go

**∞ ∈ S.** Fix C. Take y large and z a constant with ∏_{p ≤ z} (1 − 1/p) ≤ 1/(2C²). Primes
z < p ≤ y take the class 0; an integer of [1, Cy] that survives is z-smooth or is kq with q > y
prime and k < C, so at most 2^{π(z)}√(Cy) + C·π(Cy) survive. Primes p ≤ z take classes greedily,
each removing at least the proportion 1/p of what is left. The few remaining integers each get
their own prime in (y, 16y]; Chebyshev's bounds show there are enough. The Chinese remainder
theorem turns the covering into Cy consecutive composites near N ≤ (16y + 1)·4^{16y}, so the gap
containing them is at least (C/64) log N.

**A positive finite limit point.** For the gaps between primes below x (about x/log x of them):
the number of gaps equal to g is at most the number of prime pairs n, n + g below x, which by
Selberg's sieve is ≪ (g/φ(g)) x/log² x; summing over g ≤ ε log x with the bounded average of
g/φ(g) shows that at most (1/8 + o(1)) x/log x gaps are that small. The gaps sum to at most x, so
at most x/(8 log x) exceed 8 log x. Since π(x) ≥ x/(2 log x), a positive proportion of the gaps
lies in [ε log x, 8 log x]. Bolzano–Weierstrass gives a limit point in [ε, 16].

**Positive measure.** Call a gap below x good if its index is at least x/log² x and its size g
lies in (ε log x, 32 log x]; as above there are at least x/(8 log x) good gaps. If they took
fewer than c log x distinct values g, then summing the sieve bound over these values, with
Cauchy–Schwarz and ∑_{g ≤ D} (g/φ(g))² ≤ 729 D, would give fewer than x/(8 log x) good gaps. So
there are at least c log x distinct good values g. For each of them g/log x is within o(1) of the
normalised gap g/log n of a good index n, which for large x is within ρ of the compact set
K = S ∩ [ε, 64] (otherwise there would be a limit point in [ε, 64] at distance ≥ ρ from K). The
intervals (g/log x, (g + 1)/log x] are disjoint, have total length ≥ c, and lie in the closed
3ρ-neighbourhood of K. Letting ρ → 0, K has measure at least c.

## What is not here

* Hildebrand–Maier (arbitrarily large finite limit points), Pintz ([0, c] ⊂ S),
  Banks–Freiberg–Maynard (12.5%) and Merikoski (1/3, bounded gaps in S). These rest on the
  Maier matrix method or on the Maynard–Tao sieve with Bombieri–Vinogradov in a form that
  produces many primes in tuples *and* controls consecutiveness; `../BoundedGaps` only exports
  the final bounded gaps statement, not the sieve in that generality.
* Any progress on the conjecture itself. We looked at whether the repository's Lean
  Bombieri–Vinogradov theorem and PrimeGapsLib's Maynard sieve could give a new point or
  interval in S; they give nothing beyond the published results above, and formalising those
  results is a much larger project than this folder.

## Relation to formal-conjectures

The statement is formalised in
[google-deepmind/formal-conjectures](https://github.com/google-deepmind/formal-conjectures)
(`FormalConjectures/ErdosProblems/5.lean`). `Defs.lean` copies its definitions verbatim
(`primeGap` from `FormalConjecturesForMathlib/NumberTheory/PrimeGap.lean`; `normalizedGap`,
`limitPointSet`), so:

| formal-conjectures | here |
|---|---|
| `erdos_5` (open) | `Erdos5.Conjecture`, statement only |
| `erdos_5.variants.limit_point_set` (open) | `Erdos5.ConjectureSet`, statement only |
| `erdos_5.variants.westzynthius` | `Erdos5.erdos_5.variants.westzynthius` (= `Erdos5.inftyMem`), proved |
| `erdos_5.variants.goldston_pintz_yildirim` | `Erdos5.erdos_5.variants.goldston_pintz_yildirim`, proved |
| `erdos_5.variants.erdos_ricci` | `Erdos5.erdos_5.variants.erdos_ricci`, proved |
| `erdos_5.variants.hildebrand_maier`, `.hildebrand_maier_measure`, `.pintz`, `.banks_freiberg_maynard`, `.merikoski` and their measure forms | not proved here |
| `mem_limitPointSet_iff`, `isClosed_limitPointSet`, `limitPointSet_subset_Ici`, `dense_iff_limit_point_set` | same names in namespace `Erdos5` |

formal-conjectures records an earlier formal proof of the Westzynthius variant by others
(PALOMAR registry entry 2026-12-07-000058). The proof here was written independently of it. We
do not know of an earlier formal proof of the Erdős–Ricci variant or of the 0 ∈ S variant, but
have not searched exhaustively. We did not import formal-conjectures itself (it uses another
Mathlib version and the module system); the match is by copying the definitions and statements.

## Third-party code

* Definitions and the short lemmas of `Defs.lean`: formal-conjectures, Apache 2.0, © The Formal
  Conjectures Authors.
* Bounded gaps (used for 0 ∈ S): [AxiomMath/PrimeGapsLib](https://github.com/AxiomMath/PrimeGapsLib)
  (Apache 2.0; Evan Chen, Sidharth Hariharan, Kenny Lau, Bhavik Mehta, Ken Ono, Ashvin
  Swaminathan, Jesse Thorner, Yunzhou Xie and AxiomProver), with the Bombieri–Vinogradov theorem
  from [`../ElliottHalberstam`](../ElliottHalberstam); see [`../BoundedGaps`](../BoundedGaps).
* Selberg's sieve (`SelbergSieve.selberg_bound_simple`,
  `Sieve.selbergBoundingSum_ge_sum_div`): Arend Mellendijk's formalisation, Apache 2.0, in
  Mathlib and in [PrimeNumberTheoremAnd](https://github.com/AlexKontorovich/PrimeNumberTheoremAnd)
  (we use the fork AxiomMath/PrimeNumberTheoremAnd that PrimeGapsLib depends on). Only the sieve
  files of that project are used; the prime number theorem is not.
* Mathlib (Apache 2.0) for everything else, in particular `Chebyshev.eventually_primeCounting_le`,
  `Chebyshev.psi_ge`, `not_summable_one_div_on_primes`, `primorial_le_four_pow` and
  `Nat.smoothNumbersUpTo_card_le`.

## Building

Same toolchain and Mathlib pin as `../BoundedGaps` (Lean v4.33.0-rc1, Mathlib `288f16d`), on
which this project depends by path.

```
lake exe cache get
lake build
lake env lean Audit.lean
```

The first build also compiles the needed parts of PrimeNumberTheoremAnd, PrimeGapsLib and
`ElliottHalberstam` (some tens of minutes on 4 cores with the Mathlib cache); the files of this
folder then take about two minutes. No file has a `sorry`. `Audit.lean` prints

```
'Erdos5.erdos_5.variants.goldston_pintz_yildirim' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos5.erdos_5.variants.westzynthius' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos5.erdos_5.variants.erdos_ricci' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos5.ofReal_le_volume_limitPointSet_inter' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos5.exists_mem_limitPointSet_Icc' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos5.eventually_le_card_image_primeGap' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos5.card_prime_pairs_le' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos5.card_prime_pairs_le_explicit' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos5.frequently_le_normalizedGap' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos5.isClosed_limitPointSet' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos5.conjecture_iff_conjectureSet' depends on axioms: [propext, Classical.choice, Quot.sound]
```

Like `../BoundedGaps`, building here writes `ElliottHalberstam`'s build files for this Mathlib
into `../ElliottHalberstam/.lake`.

## References

* E. Westzynthius, *Über die Verteilung der Zahlen, die zu den n ersten Primzahlen teilerfremd
  sind*, Comment. Phys.-Math. Soc. Sci. Fenn. 5 (1931), 1–37.
* P. Erdős, *Some remarks on number theory*, Riveon Lematematika 9 (1955), 45–48; G. Ricci,
  *Recherches sur l'allure de la suite (p_{n+1} − p_n)/log p_n*, Colloque sur la Théorie des
  Nombres, Bruxelles 1955 (1956), 93–106. (References as given on the problem page and in
  formal-conjectures; we worked from the standard textbook form of the argument, not from the
  original papers.)
* A. Selberg, *On an elementary method in the theory of primes*, Norske Vid. Selsk. Forh. 19
  (1947), 64–67.
* D. A. Goldston, J. Pintz, C. Y. Yıldırım, *Primes in tuples I*, Ann. of Math. 170 (2009),
  819–862.
* J. Maynard, *Small gaps between primes*, Ann. of Math. 181 (2015), 383–413; D. H. J. Polymath,
  *Variants of the Selberg sieve, and bounded intervals containing many primes*, Res. Math. Sci.
  1 (2014), Art. 12.
* A. Hildebrand, H. Maier, *Gaps between prime numbers*, Proc. Amer. Math. Soc. 104 (1988), 1–9.
* J. Pintz, *Polignac numbers, conjectures of Erdős on gaps between primes, arithmetic
  progressions in primes, and the bounded gap conjecture*, in: From arithmetic to zeta-functions
  (2016), 367–384.
* W. D. Banks, T. Freiberg, J. Maynard, *On limit points of the sequence of normalized prime
  gaps*, Proc. Lond. Math. Soc. 113 (2016), 515–539.
* J. Merikoski, *Limit points of normalized prime gaps*, J. Lond. Math. Soc. 102 (2020), 99–124.
