# Erdős 307: prime range extended to 359

Run date: 11 December 2026. No solution found. Exact bounded computation; not a Lean-certified search, a solution to Erdős 307, or a claim of a new mathematical result.

## Current completed and partial scopes

| Scope | Status | Result |
|---|---|---|
| Every possible set size with every prime <=359 | Complete | No solution |
| Exactly 60 total primes, every prime <=1000 | Complete (earlier run) | No solution among 347,478,579 qualifying supports |
| Exactly 61 total primes, every prime <=1000 | Partial, 90-second limit | No solution among 506,768,350 qualifying supports visited |

## This extension

The all-size prime ceiling was extended from 349 to 359. There are exactly 72 primes <=359. The new largest primes above 349 are 353 and 359. For support sizes >=61, the extension was divided into 144 disjoint pieces by support size and the exact two largest primes. All 144 pieces completed.

| Largest prime | Completed pieces | Qualifying supports in completed pieces | Solutions |
|---:|---:|---:|---:|
| 353 | 66 | 298,930,176 | 0 |
| 359 | 78 | 976,837,644 | 0 |

Total: 1,275,767,820 qualifying supports in these disjoint extension pieces. This total excludes the reused smaller cases and the already completed 60-prime search. It is not a total of independent visits across all attempts: failed partial attempts and the separate ceiling-1000 searches overlap some completed scope. Do not add overlapping counters.

## Why this covers every possible solution through 359

- With at most 58 distinct primes, even the largest possible reciprocal sum is less than 2. Such a solution is impossible by the reciprocal-mass necessary condition.
- Every 59-prime possibility was excluded by the retained complete exact enumeration; the mass bound forces its largest prime below 793.678, so the ceiling-793 run covers all prime sizes.
- Exactly 60 total primes through 359 are included in the retained complete ceiling-1000 result.
- Any solution with >=61 total primes and largest prime <=349 is included in the retained complete baseline.
- Otherwise its largest prime is 353 or 359. For each support size k, its second largest prime has at least k-2 smaller primes. Every such second-largest choice was enumerated in one unique completed piece.

All pruning uses exact integer arithmetic. The square tests are necessary conditions; any survivor would be reconstructed and the original rational identity independently checked. No support survived both square conditions. See README.md for the reductions and implementation details.

## Runtime history and continuation

The initial four-worker batch completed 142 of 144 pieces in 197.762 elapsed seconds. Two pieces reached their individual 90-second limit. Their partial records are retained with attempt1 in the filename.

A one-worker retry reused 142 completed pieces and finished the last two in a batch taking 188.978 elapsed seconds. Its complete result is extension_summary_359_completed_run.json. Parallel piece timings are elapsed wall times and must not be added as CPU time.

The two retries completed the size-63 and size-64 pieces with exact largest primes 359 and 353. A subsequent reuse test successfully accounted for all 144 completed pieces with an intentionally nonexistent engine path, proving that no engine invocation was needed for completed pieces. Its record is resume_reuse_check.json.

## New exact traversal shortcut

After an exact prefix reciprocal sum exceeds 2, all positive continuations remain above 2. The current native source traverses such continuations using modular residues, reconstructing full integers only for leaves which survive the modular sieve. This preserves the candidate set and exact tests. Eleven completed reference scopes matched the candidate counts, search nodes, pruning counts, completion flags and solution lists; native square-filter rejection counts also matched. Records are in fast_path_crosscheck.json. The fixed-largest partition was independently checked against differences and sums of completed scopes in shard_crosscheck.json.

## Build and continue

```sh
g++ -O3 -std=c++17 exact_search_gmp.cpp -lgmpxx -lgmp -o exact_search_shards
python extend_range.py --target 359 --workers 4 --seconds-per-piece 180 --budget 360
```

The supplied ceiling-359 pieces are complete, so this command reuses them. Raising --target adds pieces for new largest primes. Completed pieces are reused; a partial piece restarts from its beginning. The batch explicitly reports any remaining partial or not-started pieces. No work remains running after this batch. The current source archive includes source and data, not a platform-specific executable.

## Scope limits

The all-size completed prime limit is 359. The separate ceiling-1000 result is complete only for exactly 60 total primes. The new exactly-61 ceiling-1000 run is incomplete and is not an exclusion of that entire scope. No finite negative computation settles the unrestricted existence question.
