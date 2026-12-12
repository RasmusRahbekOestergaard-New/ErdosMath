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

## Faster C++/GMP implementation

`exact_search_gmp.cpp` implements the same exhaustive traversal and integer
mass pruning using GMP arbitrary-precision integers. It precomputes square
residues modulo 64*63*65*11, tracks numerator/product residues during traversal,
then uses GMP's exact perfect-square predicate on survivors. Every actual
solution passes these necessary tests. Survivors are reconstructed and the
original product-of-reciprocal-sums identity is checked before reporting them.

Build on a system with a C++17 compiler and GMP development headers/libraries:

```sh
g++ -O3 -std=c++17 exact_search_gmp.cpp -lgmpxx -lgmp -o exact_search_gmp
./exact_search_gmp --size 60 --max-prime 349 --seconds 60 --output result.json
```

The `--size`, `--max-prime`, `--seconds`, and `--output` arguments have the same
meaning as the Python program. Its timer covers traversal, excluding sieve,
residue-table and pruning-table preparation. The Python timer also includes
its pruning-table setup, so timings are not identical measures. Both are
elapsed wall-clock times. A zero time limit disables the deadline.

The C++ engine was compared with the Python program for the complete 59-prime
scope and all sizes 60..68 with prime ceiling 337. Candidate counts, tree-node
counts, pruned-prefix counts, maximum visited prime, square-test survivors,
completion flags, and solution lists matched on all 10 scopes. The independent
Python program also checks its enumerator against direct Fraction-based
combination enumeration on small positive and negative cases. The native
implementations use different square filters, so counts for each individual
filter need not match. Comparison data are in gmp_crosscheck.json.

An executable compiled on the current machine is not included; rebuild from
source or use the standalone Python version. Neither engine is a Lean proof.
The counters in the C++ version are 64-bit; the supplied bounded runs are far
below their capacity. Very long future runs should add checkpointing and
counter-overflow protection. Both implementations restart a scope when rerun.

## Extending the range with disjoint pieces

The C++ engine additionally accepts `--fixed-largest r,q` with strictly
descending primes. For this option, `--max-prime` must equal r. All other
selected primes must be smaller than q, so r and q are exactly the two largest
primes. An arbitrary nonempty descending list is supported. For example:

```sh
g++ -O3 -std=c++17 exact_search_gmp.cpp -lgmpxx -lgmp -o exact_search_shards
./exact_search_shards --size 61 --max-prime 359 --fixed-largest 359,353 --seconds 90 --output piece.json
python extend_range.py --target 359 --workers 4 --seconds-per-piece 90 --budget 240
```

`extend_range.py` retains the completed all-size prime ceiling 349 and the
completed 60-prime ceiling 1000 as its baseline. It extends using sizes >=61
and new largest primes above 349. Its target must be between 349 and 1000,
because its reuse of the 60-prime result is only justified up to 1000.

For fixed largest prime r and support size k, the second largest q can be
any prime below r with at least k-2 smaller primes. These alternatives are
mutually disjoint and exhaust every possible support. The engine includes
the fixed primes in its initial numerator and product, then enumerates the
remaining k-2 primes below q with the same exact mass pruning as before.

All completed piece files are validated and reused by later invocations.
The script can therefore be rerun or called with a higher target without
repeating completed pieces. Partial pieces restart; they do not have an
internal traversal checkpoint. Reports explicitly distinguish whole-range
completion, completed pieces, and partial/not-started pieces. Counts from
disjoint pieces can be summed once each; do not combine them with overlapping
unrestricted searches. The batch deadline and individual piece deadlines
limit elapsed time, not the mathematical search parameters.

The fixed-largest extension was checked using unrestricted regression cases,
a largest-prime piece compared with the difference of two completed bounded
searches, and a two-largest-prime partition compared with its complete
one-largest-prime search. Details are in shard_crosscheck.json.

No subprocess is left running when a batch finishes. The compiled executable
is machine-specific and is not included in the downloadable source archive.

## Shortcut after reciprocal mass exceeds 2

The current native source includes a second traversal path. Once an exact
prefix has N > 2M, adding further positive reciprocal terms cannot make that
inequality fail. The remaining traversal may therefore use modular residues
alone for candidates rejected by the square-residue sieve. At surviving
leaves, full arbitrary-precision R,H are reconstructed from the chosen primes
before any integer-square or original-identity check. This removes repeated
large-integer work while preserving every candidate and rejection condition.

This path was compared against 11 completed reference runs, including the
59-prime baseline, all sizes 60..68 at ceiling 337, and a completed fixed-largest
piece. Candidate counts, tree-node and prune counts, completion flags, maximum
visited primes, square survivors and solution lists matched. The unchanged
native modular-filter counts also matched on native reference cases.
The comparison record is fast_path_crosscheck.json. Small timing differences
vary by scope; this shortcut is not claimed to give a uniform speedup.

The initial attempt at the ceiling-359 extension completed 142 of 144 pieces.
The two partial attempt records and initial summary are retained with
attempt1 in their filenames. The resumed batch reuses completed pieces and
restarts only the two partial pieces. Do not add a partial attempt count to
its later completed replacement: those visits overlap.
