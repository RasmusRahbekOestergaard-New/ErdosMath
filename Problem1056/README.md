# Erdős Problem 1056: OEIS A060427 a(15) = 34614961, a(16) = 169916011

Erdős Problem 1056 ([erdosproblems.com/1056](https://www.erdosproblems.com/1056)).

**Result: A060427 a(15) = 34614961 and a(16) = 169916011.**

a(16) = 169916011 gives k = 16 for Erdős Problem #1056 (17 equal factorials, see below).

**Priority and credit.** a(15) = 34614961 and a(16) = 169916011 were found first by Paul Lee
(OEIS A060427, Oct 30 2026), with a full write-up, code, certificates and per-prime data at
https://github.com/Paulee314/erdos1056 (exhaustive search of every prime below 170,201,504).
Everything in this folder is an independent recomputation, done before we knew of that work, with different code
(AVX-512 doubles instead of Montgomery multiplication). It agrees with Paul Lee's results exactly:
a(15) including minimality; 169916011 has 17 equal factorials; the 18 primes with 15 equal factorials below a(15);
and the 8 primes with 16 equal factorials in (a(15), 122614962) are the same primes as in his
`results/mac/close_calls_mx15plus.txt`.

a(n) is the least prime p such that some residue occurs n+1 times among 1!, 2!, …, (p−1)! (mod p).
If m₀ < … < mₙ have equal factorials mod p, the n consecutive intervals (mᵢ₋₁, mᵢ] each have
product ≡ 1 (mod p). That is the shape asked for in Erdős Problem #1056, so a(15) gives k = 15.

For p = 34614961 (prime), exactly 16 values of m have m! ≡ 33919633 (mod p):

    45566, 291444, 1119644, 3438999, 3614660, 4448849, 5767103, 11242336,
    11684541, 12800791, 18784810, 19897411, 19969551, 23762668, 33505794, 34394461

Check it yourself (a few seconds):

```python
p, t, f, ms = 34614961, 33919633, 1, []
for m in range(1, p):
    f = f * m % p
    if f == t: ms.append(m)
print(len(ms), ms)
```

## How it was established
- Every prime below 34614961 was scanned (all of 1!..(p−1)! mod p, maximum multiplicity).
  - Primes in [3, 10428008): only 10428007 has 15 or more, which is the known a(14) (`data/low_range_check.txt`).
  - Primes in [10428008, 36428008): the only prime with 16 or more is 34614961 (`data/a15_search_hits.txt`, `data/a15_search_done.txt`).
- The count was confirmed by three separate programs: the optimized search, a plain C loop, and a plain Python loop.
- `data/a15_result.txt` has the full record, including the primes with exactly 15 equal factorials below a(15).

## Code
- `search/a060427_avx512.c` is the current search program (AVX-512, p < 2^30). Build:
  `gcc -O3 -march=native -fopenmp -DNV=8 -DSHIFT=16 -DBIGP -o a060427 a060427_avx512.c`.
  Usage: `./a060427 lo hi report` prints primes in [lo, hi) with at least `report` equal factorials.
  It checks Wilson's theorem for every prime as a built-in sanity check.
- `search/run.sh` is the resumable driver for the a(16) search (17 equal factorials), starting above a(15).
- `search/legacy/` is the original program used to find a(15) (p < 2^26).
- `verify/` has small independent checkers (C and plain Python) and the heuristic estimate script.

## a(16) = 169916011
OEIS A060427 lists a(16) = 169916011 (Paul Lee, exhaustive search of every prime below 170,201,504).
Our search stopped once that was published. We verified independently that this prime has 17 equal
factorials (m! ≡ 140320727 for 17 values of m; see `data/a16_upper_bound.txt`).

Our own search covered every prime in (34614961, 122614962) and found no prime with 17 equal factorials there,
so a(16) > 122614962 is confirmed independently; the range [122614962, 169916011) was not searched by us.
`data/a16_done.txt` lists finished blocks. `data/a16_hits.txt` lists the 8 primes with 16 equal factorials
found in that range (all verified with two independent programs).

## Related
- Agustín-Aquino & Hernández Santiago, *Infinite tetrads of congruent factorials* (infinitely many primes with
  four factorials ≡ 1): https://github.com/octavioalberto/tetrads
