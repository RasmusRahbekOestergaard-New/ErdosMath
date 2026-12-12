# Erdős 307: exactly 125 primes on each side is impossible

**Result.** There do not exist finite sets P,Q of positive primes, each containing exactly 125 elements, such that

\[
\left(\sum_{p\in P}\frac1p\right)\left(\sum_{q\in Q}\frac1q\right)=1.
\]

This statement covers primes of every size. It is an elementary restricted-case consequence of the standard denominator and reciprocal-mass arguments. No claim of novelty is made. It does not settle Erdős problem 307 with arbitrary cardinalities.

## Proof

Assume such P,Q exist. Define

\[
A=\prod_{p\in P}p,\quad U=\sum_{p\in P}A/p,\qquad
B=\prod_{q\in Q}q,\quad V=\sum_{q\in Q}B/q.
\]

All products are positive. The assumed identity is equivalent to UV=AB.

### 1. The sets are disjoint

For each p in P, every term of U except A/p is divisible by p, while A/p is not divisible by p because the primes in a set are distinct. Hence gcd(U,A)=1. Similarly gcd(V,B)=1.

From UV=AB it follows that A divides V and B divides U. Write V=tA and U=sB, where s,t are positive integers. Substitution gives st=1, so s=t=1. Thus U=B and V=A. Consequently gcd(A,B)=gcd(A,U)=1, and P,Q are disjoint.

### 2. Neither set can contain 2

The numerator U is odd in either of the following cases:

- If 2 is absent from P, each of its 125 terms A/p is odd, and the sum of an odd number of odd integers is odd.
- If 2 is present in P, the term A/2 is odd and all other terms A/p are even, again making U odd.

Likewise V is odd, because Q also has odd cardinality 125. Hence UV is odd. The equality UV=AB forces both A and B to be odd. Therefore 2 is absent from both sets.

This parity argument applies whenever both cardinalities are odd, not only to 125. The generic list version is proved in Parity.lean.

### 3. There is too little reciprocal mass

The union P union Q now consists of exactly 250 distinct odd primes.

Let r1<...<r250 be the first 250 odd primes, from 3 through 1597. Any increasing list of 250 distinct odd primes has its ith member at least ri. Therefore

\[
\sum_{p\in P}\frac1p+\sum_{q\in Q}\frac1q
\le\sum_{i=1}^{250}\frac1{r_i}
<\frac{1764}{1000}<2.
\]

The middle sum is approximately 1.7633447482188447. The strict rational inequality is checked using integers; this displayed decimal approximation is not used as a proof step.

On the other hand, writing x=sum(P reciprocals), y=sum(Q reciprocals), the hypothesis gives x,y>0 and xy=1. By AM-GM,

\[
x+y\ge2\sqrt{xy}=2.
\]

This contradicts x+y<2. Therefore no such P,Q exist. **QED.**

## Independent bound using only divisibility by 2,3,5

The first 250 odd-prime enumeration can be replaced by an even simpler finite sieve bound. Every odd prime belongs to the increasing sequence of integers n>=3 satisfying

- n is 3 or 5; or
- n is divisible by none of 2,3,5.

Let a1<...<a250 be the first 250 members of this larger sequence. They end at 931. Since every odd prime is an eligible integer, ri>=ai. Exact arithmetic gives

\[
\sum_{i=1}^{250}\frac1{a_i}
\approx1.9496650321538525
<\frac{39}{20}=1.95<2.
\]

This weaker upper bound is already sufficient for the contradiction. FiniteBounds.lean verifies that the listed 250 sieve candidates are exactly all eligible integers below 932, their count, their common product denominator and numerator, and the strict rational bound. Thus this alternative avoids relying on the identification of the first 250 odd primes in the Lean part of the finite calculation.

## What was checked in Lean

- Parity.lean proves that for distinct lists of numbers each equal to 2 or odd, odd list size gives an odd product-denominator numerator. It then proves that two such odd-size lists satisfying the cross-multiplied identity must both omit 2.
- FiniteBounds.lean checks the finite list lengths, common products and numerator sums, and exact bounds below 1.764 and 1.95. It completely verifies the sieve candidate list by a finite divisibility computation. The identification of the odd-prime list is checked independently by Python trial division; it is not asserted as a Lean primality-prefix theorem.
- The complete arbitrary-finite-prime-set statement, its coprimality/disjointness reduction, the ordered-prefix comparison, and AM-GM are proved in this written argument. They have not all been connected into a single universal Lean theorem in this package.
- Both Lean modules compile without proof placeholders or native_decide. Printed axiom dependencies are standard propext, Classical.choice and Quot.sound for the parity argument, and no axioms for the finite arithmetic certificates.

Accordingly this is a complete written mathematical proof with mechanically checked components, not a claim that the entire universal 125/125 theorem has been fully formalized in Lean.

## Reproduce

Lean 4.36.0 and its bundled Std library suffice; Mathlib is not required for the supplied component checks.

```sh
lean Parity.lean
lean FiniteBounds.lean
python verify_bounds.py
```

Exact integers, rational numerators/denominators and the finite lists are in exact_bounds.json. Decimal values are display-only. The Python verifier uses the standard library only.

## Scope

The oddness of both cardinalities is essential to this particular exclusion of 2. This proof does not rule out 126 primes per side, or arbitrary other cardinalities, and does not resolve the unrestricted problem.

Problem reference: https://www.erdosproblems.com/307
