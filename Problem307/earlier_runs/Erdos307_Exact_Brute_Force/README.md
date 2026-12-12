# Exact bounded search for Erdős problem 307

This package searches for finite sets of distinct primes P,Q satisfying
(sum_{p in P} 1/p)(sum_{q in Q} 1/q) = 1.
It uses Python 3's standard library and has no external package dependency.

## Run

```sh
python exact_search.py --size 59 --max-prime 793 --seconds 30 --output result.json
```

`--size` is the number of primes in the combined set P union Q.
`--max-prime` is an inclusive bound on every prime in that set.
`--seconds` limits one run; 0 disables the wall-clock limit.
The script does not resume a timed-out run: rerunning starts that scope again.
Large prime ceilings allocate a sieve through the specified ceiling.

Read `complete_for_stated_size_and_prime_ceiling` before interpreting a run.
A partial run does not exclude its full stated scope. Even a complete run
says nothing about primes above its ceiling or other numbers of primes.

## Why the search can avoid all partitions

For a nonempty finite set P of primes, let A=product(P) and U=sum(A/p).
For every p in P, exactly one term of U is nonzero modulo p, so gcd(U,A)=1.
The sum U/A is in lowest terms. If a partner Q exists, with product B and
numerator V, the reduced fraction identity U/A = B/V forces U=B and V=A.
Consequently P and Q are disjoint.

For their combined support S, put R=product(S), H=sum(R/r).
If S admits a solution partition, then R=AB and
H=UB+VA=B^2+A^2. Therefore

H+2R=(A+B)^2 and H-2R=(A-B)^2.

Every solution passes both square tests. A fixed support can be rejected
without trying its exponentially many partitions. Passing the square tests
is not sufficient, so the script reconstructs A and B from the square roots,
factors them over the proposed support, and verifies the original reciprocal
identity independently using fractions.Fraction before reporting a solution.

## Exact mass pruning

For a solution, sum_{r in S}1/r >= 2 by AM-GM. This sum is not an integer:
its fraction has denominator R>1 in lowest terms, by the same argument as
above. Hence it must be strictly greater than 2.

At every search prefix, the largest possible remaining reciprocal mass is
obtained by taking the smallest available primes. The code compares that
upper bound with 2 by integer cross-multiplication. No floating-point
arithmetic is used for any mathematical rejection. Timings use floating-point
wall-clock measurements only.

## Why the 59-prime run covers all prime sizes

If S has 59 primes and largest prime r, its other 58 reciprocal terms sum
to at most S58, the sum of reciprocals of the first 58 primes. Exact Fraction
arithmetic gives S58 < 2 and floor(1/(2-S58)) = 793.
Thus sum(S)>2 requires r < 1/(2-S58) = 793.677972... .
Every such prime is <= 787; a ceiling of 793 covers all possibilities.
This argument applies to 59 primes, not to the subsequent 60- and 61-prime
runs, which remain bounded by their stated prime ceilings.

## Verification and limitations

Every run first checks the enumerator against independent direct combination
enumeration and exact Fraction sums on small examples at several thresholds.
These include qualifying and rejected supports. A fabricated pair of square
conditions is also checked to ensure square-test survivors alone are not
mistaken for actual solutions.

The 59-prime run reproduces the previously reported 49,961 qualifying supports
and zero survivors. This is a reproduction of known mathematics, not a new
solution to the problem. These scripts and their output are exact computation,
not a Lean formalization. Search output should be independently reviewed before
being used as part of a mathematical proof. No primality/factorization claims
about enormous external integers are involved: all searched primes come from
the bounded sieve.

Reference for the problem and existing bounds:
https://www.erdosproblems.com/307
https://github.com/ElVec1o/erdos307
