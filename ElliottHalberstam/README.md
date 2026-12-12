# The Elliott–Halberstam conjecture in Lean

Not an Erdős problem, but close to several of them: the Elliott–Halberstam conjecture says that the
primes are well distributed in arithmetic progressions on average over moduli q up to x^θ, for every
θ < 1. Writing π(x; q, a) for the number of primes p ≤ x with p ≡ a (mod q),

> for every θ < 1 and A > 0, ∑_{1 ≤ q ≤ x^θ} max_{(a,q)=1} |π(x; q, a) − π(x)/φ(q)| ≪ x / (log x)^A.

It is **open**. The Bombieri–Vinogradov theorem gives it for θ < 1/2, and Friedlander and Granville
showed it fails if the sum runs over all q ≤ x. Under it, Maynard's sieve gives bounded gaps
between primes of at most 12 (Polymath 8b).

## What is in Lean

`ElliottHalberstam/Basic.lean` (Mathlib only):

| Name | What it is |
|---|---|
| `EHLevel θ` | EH(θ), the bound above at a fixed level θ, with π(x; q, a) |
| `ElliottHalberstamConjecture` | EH(θ) for every θ < 1 (open, stated as a `Prop`) |
| `BombieriVinogradovStatement` | EH(θ) for every θ < 1/2 (a theorem, stated, not proved) |
| `FriedlanderGranvilleStatement` | Failure with the sum over all q ≤ x (**proved**, see below) |
| `FriedlanderGranvilleStrongStatement` | Failure already with the sum over q ≤ x/(log x)^B, for every B: the real Friedlander–Granville theorem (stated, not proved) |
| `EHLevelPsi θ`, `ElliottHalberstamConjecturePsi`, `BombieriVinogradovStatementPsi` | The same with ψ(x; q, a) = ∑_{n ≤ x, n ≡ a} Λ(n) and ψ(x)/φ(q), the form used by GPY, Maynard and Polymath |

Proved, with no `sorry`:

| Theorem | Statement |
|---|---|
| `elliottHalberstamConjecture_iff` | Unfolded, the conjecture has exactly the shape of the formal-conjectures statement |
| `E_one`, `EPsi_one` | The error term for q = 1 is 0 |
| `EHLevel.mono`, `EHLevelPsi.mono` | EH(θ) implies EH(θ′) for θ′ ≤ θ |
| `ehLevel_of_nonpos`, `ehLevelPsi_of_nonpos` | EH(θ) holds trivially for θ ≤ 0 |
| `ElliottHalberstamConjecture.bombieriVinogradov` (and `Psi`) | The conjecture contains the Bombieri–Vinogradov range |
| `half_le_E` | E(x; q) ≥ 1/2 for every prime q with π(x) + 1 < q, when x ≥ 2 |
| `sum_E_Icc_ge` | ∑_{q ≤ x} E(x; q) ≥ π(x)/4 − 1 |
| `friedlanderGranvilleStatement` | The bound fails with the sum over all q ≤ x |
| `FriedlanderGranvilleStrongStatement.weak` | The strong Friedlander–Granville statement implies the weak one |

```
'ElliottHalberstam.EHLevel.mono' depends on axioms: [propext, Classical.choice, Quot.sound]
'ElliottHalberstam.ehLevel_of_nonpos' depends on axioms: [propext, Classical.choice, Quot.sound]
'ElliottHalberstam.ElliottHalberstamConjecture.bombieriVinogradov' depends on axioms: [propext, Classical.choice, Quot.sound]
'ElliottHalberstam.friedlanderGranvilleStatement' depends on axioms: [propext, Classical.choice, Quot.sound]
```

(The other theorems listed give the same three axioms.) The π and ψ forms are classically
equivalent by partial summation; that equivalence is not formalised here.

## The endpoint is elementary in the form usually written down

`ElliottHalberstam/Endpoint.lean` proves `FriedlanderGranvilleStatement`, which formal-conjectures
lists as the Friedlander–Granville theorem and leaves as `sorry`. With the sum over **all** q ≤ x
no deep input is needed. Take a prime q with π(x) + 1 < q ≤ x. There are q − 1 > π(x) reduced
classes mod q and only π(x) primes up to x, so some reduced class has no prime, while the class of
2 has one. So E(x; q) ≥ 1/2 whatever π(x)/φ(q) is. There are at least π(x)/2 − 2 such q, hence
∑_{q ≤ x} E(x; q) ≥ π(x)/4 − 1, and Chebyshev's bound π(x) ≫ x / log x (in Mathlib) shows this is
not O(x / (log x)²).

This is not a new theorem and it is not what Friedlander and Granville proved. Their result is
that the bound fails already for q ≤ x/(log x)^B, for every B, which needs their work on
irregularities of primes in progressions (Maier's method). That is recorded as
`FriedlanderGranvilleStrongStatement`, unproved.

## How far a proof of the conjecture itself can get

We have no proof of the conjecture and no idea that goes beyond the literature. Where the known
methods stop:

* **θ < 1/2 (Bombieri–Vinogradov).** The proof uses the large sieve inequality, a combinatorial
  identity for Λ (Vaughan), and the Siegel–Walfisz theorem for small moduli. The large sieve
  bounds ∑_{q ≤ Q} ∑_χ |∑_{n ≤ N} a_n χ(n)|² by (N + Q²)∑|a_n|², and the Q² term is what
  caps the method at Q = x^{1/2}. Reaching θ = 1/2 this way is as strong as the generalised
  Riemann hypothesis on average, and no one knows how to get past it for general moduli with the
  maximum over a.
* **θ slightly above 1/2.** Bombieri–Friedlander–Iwaniec, Zhang and Polymath 8a go beyond 1/2
  (up to about 1/2 + 7/300), but only for a fixed residue or for smooth moduli, without the
  maximum over a. They rely on Deligne's bounds for Kloosterman-type sums. None of this gives
  EH(θ) as stated for any θ > 1/2.
* **θ near 1.** Nothing is known. Friedlander–Granville shows the statement cannot be pushed to
  q ≤ x/(log x)^B, so any proof has to use the x^θ cutoff.

What can realistically be formalised next, in order of size: the equivalence of the π and ψ
forms of the conjecture (partial summation plus a bound for prime powers in progressions), the
large sieve inequality, and then Bombieri–Vinogradov conditional on Siegel–Walfisz (which is not
in Mathlib). Each is a substantial project; none of them proves the conjecture.

## Prior art

The π form is the statement `ElliottHalberstamConjecture.elliott_halberstam` of
[google-deepmind/formal-conjectures](https://github.com/google-deepmind/formal-conjectures)
(`FormalConjectures/Wikipedia/ElliottHalberstamConjecture.lean`, Apache 2.0), which also states the
Bombieri–Vinogradov and Friedlander–Granville variants. We follow its conventions (integer x > 2,
q from 1 to ⌊x^θ⌋, an explicit constant C) and restate it here so the project needs only Mathlib.

## Building

```
lake exe cache get
lake build
```

## References

* P. D. T. A. Elliott and H. Halberstam, *A conjecture in prime number theory*, Symposia
  Mathematica IV (1968/69), 59–72.
* J. Friedlander and A. Granville, *Limitations to the equi-distribution of primes I*, Ann. of
  Math. 129 (1989), 363–382.
* D. H. J. Polymath, *Variants of the Selberg sieve, and bounded intervals containing many primes*,
  Res. Math. Sci. 1 (2014).
