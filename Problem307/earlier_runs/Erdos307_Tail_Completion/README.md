# Algebraic completion of fixed prime cores

Checked with Lean 4.36.0 on 11 December 2026. This is a known type of algebraic reduction, not a claimed new number-theory result or a solution to Erdős 307.

## Mathematical setup

Choose disjoint finite prime cores P0,Q0. Write a=product(P0), b=product(Q0), u=sum(a/s for s in P0), v=sum(b/t for t in Q0). Empty cores use the conventional product 1 and sum 0. Seek a fresh prime p on the first side and a fresh prime q on the second, distinct from each other and every core prime.

For prime-reciprocal sums the reduced denominator is exactly the product of the primes. Therefore a solution forces the two numerator/product equations:

u*p+a=b*q,
v*q+b=a*p.

Eliminating p and q gives, with D=a*b-u*v:

D*p=a*v+b*b,
D*q=a*a+b*u.

If b>0, the equations force D>0. Consequently each fixed core pair has at most one candidate pair:

p=(a*v+b*b)/D,
q=(a*a+b*u)/D.

The quotients must be positive integers, prime, distinct and absent from the cores. A failed divisibility check excludes all such p,q with no upper bound on their sizes. Candidates which pass must still be checked in the original prime-set problem.

## What the Lean file proves

The file treats a,b,u,v,p,q as natural numbers and ASSUMES the two linear equations. It proves:

1. Both elimination identities before subtraction.
2. The strict inequality u*v<a*b if b>0.
3. Both products D*p and D*q above.
4. Failure of the first divisibility condition excludes every natural-number solution of the two equations.
5. Under b>0, any two pairs satisfying the equations are equal.

The finite-prime-set definitions, their reduced-denominator argument, the translation to these equations, the displayed rational quotient formulas, and any exhaustive classification of cores are NOT formalized in this file. No global exclusion or search completeness is claimed. This development concerns one added prime per side; other ways of choosing the unknown tail require their own reduction.

All six declarations compile with no proof placeholders or native_decide. Printed axiom dependencies are standard propext and Quot.sound. See verification.txt for the exact output.

## Why it is a different search direction

A bounded-prime search asks whether any selected primes up to a ceiling work. This reduction instead fixes cores and determines the only possible remaining primes, however large. To obtain a global nonexistence proof one would still need an argument covering all possible cores. Checking arbitrary individual cores is not such a proof.

A useful next research goal is a structural reason that the required divisibility fails for an entire parametrized class of cores. No such new broad obstruction has been established here.

Related core-based methods are described in existing work:
https://github.com/ElVec1o/erdos307
https://www.erdosproblems.com/307

## Reproduce

Install Lean using its official version manager:
https://lean-lang.org/install/manual/

Then from this folder run:

```sh
lean TailCompletion.lean
```

Only Lean's bundled Std library is required. Mathlib is not required for these algebraic lemmas.
