# Erdős 307: exact brute-force experiment

Run date: 11 December 2026. No solution was found. This is a bounded computational experiment, not a solution to Erdős 307 or a claim of a new mathematical result.

## Completed coverage

All possible solutions whose combined prime set uses only primes <= 313 were excluded. There are 65 primes in this range. At most 58 distinct primes cannot have reciprocal mass >= 2, using the exact sum of the first 58 primes. Every possible 59-prime support is covered by the separate complete run with prime ceiling 793. Runs for sizes 60 through 65 with ceiling 313 all finished. These statements concern the Python computation and accompanying mathematical reductions, not a Lean-certified enumeration.

## Individual runs

Counts are qualifying combined prime sets with reciprocal sum > 2. They are not counts of games, partitions, individual primality checks, or all combinations before pruning. Scopes overlap between some rows; do not sum overlapping runs.

| Primes in combined set | Prime ceiling | Qualifying sets checked | Finished stated scope? | Seconds | Solutions |
|---:|---:|---:|:---:|---:|---:|
| 59 | 793 | 49,961 | Yes | 0.121 | 0 |
| 60 | 1000 | 18,249,330 | No | 30.001 | 0 |
| 60 | 313 | 77,036 | Yes | 0.449 | 0 |
| 60 | 500 | 18,119,866 | No | 30.002 | 0 |
| 61 | 313 | 54,200 | Yes | 0.359 | 0 |
| 61 | 350 | 8,220,887 | No | 30.001 | 0 |
| 62 | 313 | 11,523 | Yes | 0.101 | 0 |
| 63 | 313 | 1,102 | Yes | 0.016 | 0 |
| 64 | 313 | 51 | Yes | 0.002 | 0 |
| 65 | 313 | 1 | Yes | 0.001 | 0 |

## Interpretation

The largest single run checked 18,249,330 qualifying 60-prime supports with all primes <= 1000 in 30 seconds; it did not finish. Other timed-out runs are partial as well. Concurrent runs share CPU time, so elapsed times are not directly comparable hardware throughput measurements.

Integer pruning plus necessary square tests makes brute force substantially more practical than enumerating every partition of every support. However, the search space grows quickly with the prime ceiling and support size. No finite negative search settles the unrestricted existence question.

## Reproduce

```sh
python exact_search.py --size 59 --max-prime 793 --seconds 30 --output result_59.json
python exact_search.py --size 60 --max-prime 313 --seconds 30 --output result_60_313.json
python exact_search.py --size 61 --max-prime 313 --seconds 30 --output result_61_313.json
python exact_search.py --size 60 --max-prime 1000 --seconds 30 --output partial_60_1000.json
```

Repeat the ceiling-313 run for sizes 62, 63, 64, and 65 to reproduce all completed small-range coverage. See README.md for the mathematical argument, assumptions, pruning, reconstruction, and limitations. Time-limited runs are not deterministic in their final visited candidate count.
