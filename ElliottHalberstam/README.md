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
| `FriedlanderGranvilleStatement` | Failure with the sum over all q ≤ x (a theorem, stated, not proved) |
| `EHLevelPsi θ`, `ElliottHalberstamConjecturePsi`, `BombieriVinogradovStatementPsi` | The same with ψ(x; q, a) = ∑_{n ≤ x, n ≡ a} Λ(n) and ψ(x)/φ(q), the form used by GPY, Maynard and Polymath |

Proved, with no `sorry`:

| Theorem | Statement |
|---|---|
| `elliottHalberstamConjecture_iff` | Unfolded, the conjecture has exactly the shape of the formal-conjectures statement |
| `E_one`, `EPsi_one` | The error term for q = 1 is 0 |
| `EHLevel.mono`, `EHLevelPsi.mono` | EH(θ) implies EH(θ′) for θ′ ≤ θ |
| `ehLevel_of_nonpos`, `ehLevelPsi_of_nonpos` | EH(θ) holds trivially for θ ≤ 0 |
| `ElliottHalberstamConjecture.bombieriVinogradov` (and `Psi`) | The conjecture contains the Bombieri–Vinogradov range |

```
'ElliottHalberstam.EHLevel.mono' depends on axioms: [propext, Classical.choice, Quot.sound]
'ElliottHalberstam.ehLevel_of_nonpos' depends on axioms: [propext, Classical.choice, Quot.sound]
'ElliottHalberstam.ElliottHalberstamConjecture.bombieriVinogradov' depends on axioms: [propext, Classical.choice, Quot.sound]
```

(The other theorems listed give the same three axioms.) The π and ψ forms are classically
equivalent by partial summation; that equivalence is not formalised here.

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
