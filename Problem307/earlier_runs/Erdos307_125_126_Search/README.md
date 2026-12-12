# Exact bounded search: 125 primes versus 126 primes

This package contains the completed search and performance work from the latest batch. All searches have finished; no larger batch is left running.

## Completed result

There is no solution with exactly 125 primes on one side and 126 on the other when every prime is at most 1613. The unrestricted 125/126 case and Erdős problem 307 remain unresolved by this work. This is exact bounded computation, not a fully Lean-certified search or a claim of a new general mathematical result.

## Build and run

The native programs require a C++17 compiler and GMP development headers/libraries.

```sh
g++ -O3 -std=c++17 omission_search.cpp -lgmpxx -lgmp -o omission_search
g++ -O3 -std=c++17 reference_search.cpp -lgmpxx -lgmp -o reference_search
python crosscheck.py
./omission_search --left-size 125 --right-size 126 --max-prime 1613 --seconds 60 --output result.json
```

The archive contains source and data, not machine-specific executables. `omission_search_v1.cpp` records the first, slower version of the new method. The current omission_search.cpp includes the later checked shortcuts.

## What the method enumerates

Any solution has disjoint sets, so their combined support has 251 distinct primes. For a pool of n primes, the program enumerates the n-251 primes omitted from the pool. This is more efficient than enumerating 251 included primes when the pool is only slightly larger than 251.

Let K be the product of every pool prime and H=sum(K/p) over the pool. For an omitted set T, write d=product(T) and

h=H-sum(K/p for p in T).

For the remaining support S, its product and reciprocal numerator are R=K/d and N=h/d. These divisions are exact. A solution partition requires N+2R and N-2R both to be squares. Multiplying each by the square d^2 gives the equivalent integer square tests

d*(h+2K), d*(h-2K).

The program first rejects impossible residues, then applies GMP's exact square predicate. A survivor would be reconstructed into the only possible products A,B, split over the selected primes, checked in the original reciprocal-product equation, and checked for the requested side sizes. Valid solutions of other cardinalities would be preserved separately, not silently discarded.

## Exact mass pruning

A solution requires the combined reciprocal sum to be at least 2. A nonempty finite sum of distinct-prime reciprocals has nontrivial reduced denominator, so this sum cannot equal the integer 2. Therefore h>2K is necessary.

When more omissions remain, removing the largest available primes loses the least reciprocal mass. If even that best continuation has mass <=2, the entire prefix is rejected. Its number of completions is recorded using an exact binomial coefficient.

Conversely, removing the smallest available primes loses the most mass. If even that worst continuation remains above 2, all continuations qualify. The optimized traversal then uses modular residues until a leaf passes the residue screens, reconstructing full integers only when needed. The extra screen modulo 17*19*23*31*37*41 is computed from the few omissions.

No floating-point arithmetic is used for mathematical decisions. Timing uses elapsed wall-clock measurements only. Counters have overflow guards. A completed run checks that mass-rejected supports plus qualifying supports equal its theoretical scope size.

## Partial and resumable pieces

`--seconds 0` disables the traversal deadline. Timed-out results are explicitly marked incomplete and do not exclude their full scope.

`--require-largest 1` requires the prime ceiling itself to appear in the selected support. `--omit-prefix 5,17` fixes the exact first omitted primes, in ascending order, with every earlier unlisted prime retained. Such pieces are disjoint when constructed as a complete prefix partition. Completed piece files can be retained for later work, but this package does not include an automatic batch-resumption orchestrator. A partial individual traversal restarts from its beginning.

The engine is intended for small complements and limits the total number of omissions to 12. Increasing the pool can still cause enormous combinatorial growth despite this optimization.

## Verification

crosscheck.py compares the new traversal against the previous independent included-prime traversal on six completed scopes, including both target-sized ranges through 1607 and 1609. It also checks required-largest coverage against a difference of completed runs, checks that first-omission pieces partition a nontrivial complete scope, and independently verifies the scaled-square identities using direct products and sums.

The full 1613 result was also run with both versions of the omission engine. Coverage counts, qualifying counts, nodes, pruned-prefix counts and outcomes matched; the stronger modular screen changes intermediate rejection counts. These records are crosscheck_results.json, crosscheck_results_v1.json and fast_path_check.json.

Recorded scopes overlap. Do not add them as though they were distinct experiments over disjoint support sets. This program has not established a new universal restriction or a full proof of nonexistence.
