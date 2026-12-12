# Earlier runs (Rasmus' packages)

These three packages are from earlier sessions, copied here unchanged. Each has its own README and REPORT.

| Folder | Contents | Main result |
|---|---|---|
| `Erdos307_Exact_Brute_Force/` | `exact_search.py`: exact search with Python's standard library. It uses mass pruning (Σ 1/p > 2) and the square test, then rebuilds and checks any survivor with `Fraction`. | 59 primes: complete, 0 solutions. Sizes 60–65 with every prime ≤ 313: complete, 0. |
| `Erdos307_Range_Extension/` | The same engine, run in disjoint pieces (by set size and the two largest primes), plus a GMP cross-check. | Every set size with every prime ≤ 359: complete, 0 solutions. Exactly 60 primes, all ≤ 1000: complete (347,478,579 sets with Σ 1/p > 2), 0. Exactly 61 primes, all ≤ 1000: partial. |
| `Erdos307_Nonexistence_Attempt/` | `PROOF_ATTEMPT.md` and two Lean files: a nonexistence attempt that is explicitly **incomplete**. | Records why uniform contraction and fixed-core descent fail, and the exact gap that is left. |

These searches limit the size of *every* prime. The level-60 search in `../search/` and `../notes.md`
§7 instead allows the largest prime r to be arbitrarily large.
