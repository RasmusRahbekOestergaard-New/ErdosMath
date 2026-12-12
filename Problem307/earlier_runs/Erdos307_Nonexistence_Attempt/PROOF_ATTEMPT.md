# Attempt to prove nonexistence in Erdős problem 307

**Status: incomplete. No proof of the main nonexistence claim has been obtained.**

This note records a rigorous starting reduction, two routes that do not finish the proof, and the precise missing argument. The checked lemmas are not new number-theory results. In particular, the arithmetic-derivative reformulation is longstanding, and the large growth witness below is taken from existing work.

## 1. Assume a solution exists

Suppose finite sets of primes P,Q satisfy

\[
\left(\sum_{p\in P}\frac1p\right)\left(\sum_{q\in Q}\frac1q\right)=1.
\]

Both sets are nonempty. Put

\[
A=\prod_{p\in P}p,\quad U=\sum_{p\in P}A/p,\qquad
B=\prod_{q\in Q}q,\quad V=\sum_{q\in Q}B/q.
\]

For every prime p in P, all terms of U except A/p vanish modulo p. That remaining term is nonzero modulo p, because the primes are distinct. Hence gcd(U,A)=1. Similarly gcd(V,B)=1.

The assumed equality gives UV=AB. Since gcd(U,A)=1, A divides V; since gcd(V,B)=1, B divides U. Write V=tA and U=sB, with positive integers s,t. Then st=1, forcing

\[
U=B,\qquad V=A.
\]

In particular gcd(A,B)=1, so P and Q are disjoint. Since A,B>=2, they cannot be equal.

## 2. The exact dynamical problem

The arithmetic derivative is defined by D(1)=0, D(p)=1 on primes and

\[
D(mn)=D(m)n+mD(n).
\]

For a squarefree product A of the primes in P, D(A)=U. Thus a hypothetical solution yields

\[
D(A)=B,\qquad D(B)=A,
\]

with A and B distinct, coprime and squarefree. Conversely, such a pair supplies a solution to the original question.

Taking A<B, the first step increases ordinary size and the second decreases it:

\[
D(A)>A,\qquad D(B)<B.
\]

This is not itself contradictory. Proving that such a two-cycle cannot occur is the unresolved part of the original problem, not an available lemma.

Ufnarovski and Åhlander's 2003 paper states the negative prime-reciprocal claim as Conjecture 4 and derives it from this period-two problem. Merely renaming the target as an arithmetic-derivative statement does not solve it.

## 3. Attempt A: force a uniform change in ordinary size

A tempting shortcut is to prove that D(D(n))<n for every squarefree n>1. That would exclude a return to n. It is false.

The opposite inequality is also unavailable as a universal rule: for the squarefree value n=30,

\[
D(30)=31,\qquad D(D(30))=1<30.
\]

For the other direction, take A to be the product of every prime from 7 through 373, except 307,317,359. There are 68 distinct primes in this list. Exact arithmetic gives

\[
D(A)=30C>A,\qquad 31C>A,
\]

where C is recorded in counterexample_data.json. The product rule implies

\[
D(D(A))=D(30C)=31C+30D(C)\ge31C>A.
\]

No primality or complete factorization of C is needed for this lower bound. This witness is known; it was reproduced rather than discovered here.

| Squarefree input | First derivative | Second derivative compared with the input |
|---|---|---|
| 30 | Larger | Smaller |
| The listed 68-prime product | Larger | Larger |

Thus even among squarefree numbers whose first derivative increases, the second derivative can fall on either side of the starting value. This does not imply a return equality exists: the domain is discrete. It only rules out this particular proof shortcut. A different, more sophisticated potential function has not been ruled out by this calculation.

FailedContraction.lean checks the finite list's trial-primality and distinctness, the exact product/numerator identities and the two-step growth consequence under the standard derivative axioms. The function D is quantified with its axioms; a global arithmetic-derivative implementation and a Mathlib squarefree predicate are not defined in that file. The elementary implication from a distinct-prime product to squarefreeness is used in this written explanation.

## 4. Attempt B: descend while retaining the two cores

Choose one prime p from P and q from Q. Let P0,Q0 be the remaining prime cores. Write a,b for their products and u,v for their reciprocal numerators. The reduced-denominator identities force

\[
up+a=bq,\qquad vq+b=ap.
\]

With E=ab-uv, elimination gives

\[
Ep=av+b^2,\qquad Eq=a^2+bu,
\]

and E>0. Therefore the pair p,q is uniquely determined by the fixed cores.

One might try to contradict minimality by replacing p,q with smaller primes. That cannot work if the cores are unchanged: any other pair satisfying the same equations equals the original pair. TailCompletion.lean proves this uniqueness and its explicit no-smaller-tail consequence.

A successful descent would therefore need to change the cores too. No transformation has been found here that simultaneously preserves primality, distinctness, the reciprocal identity, and a strictly smaller positive measure. Assuming such a transformation without proving these properties would leave the main gap hidden.

## 5. Integrality alone does not give a contradiction

The claim that the completion quotients are always nonintegral is false without additional hypotheses. For cores P0={2}, Q0={5}, we have a=2,b=5,u=v=1. Then E=9 and

\[
p=27/9=3,\qquad q=9/9=1.
\]

Both elimination equations hold, but q=1 is not prime. This is the familiar weakened identity (1/2+1/3)(1+1/5)=1. It is not a solution to Erdős 307. The example shows that a universal contradiction based solely on integrality would need to use the extra admissibility conditions; it does not refute a stronger prime-specific obstruction.

## 6. The open gap

The established reduction leaves the task of excluding all distinct, coprime, squarefree two-cycles of the arithmetic derivative. The naive size argument fails. Descent with unchanged cores is impossible. A core-changing descent or another prime-specific structural obstruction has not been established.

**There is no complete nonexistence proof in this package.** No Lean theorem for the main conjecture is asserted with a placeholder or unproved axiom. The unresolved statement remains in this note, explicitly marked as open.

## Sources

- V. Ufnarovski and B. Åhlander, *How to Differentiate a Number*, Journal of Integer Sequences 6 (2003), Article 03.3.4, especially section 2 and Conjecture 4: https://cs.uwaterloo.ca/journals/JIS/VOL6/Ufnarovski/ufnarovski.pdf
- V. Bonfioli, current repository and discussion of the known growth witness and obstructions: https://github.com/ElVec1o/erdos307
- Problem statement: https://www.erdosproblems.com/307

## Reproduce the checks

Lean 4.36.0 with its bundled Std library is sufficient; Mathlib is not required for these partial algebraic checks.

```sh
lean FailedContraction.lean
lean TailCompletion.lean
python verify_counterexample.py
```

The Lean declarations compile without proof placeholders or native_decide. They use only standard logical axioms propext and Quot.sound, or no axioms, as shown in verification.txt. The independent Python check uses exact integers and trial division for the listed small primes. These checks certify the partial statements and the failed-proof obstruction, not the main conjecture.
