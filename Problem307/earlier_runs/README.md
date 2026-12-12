# Earlier runs (Rasmus' packages)

These packages are from earlier sessions, copied here unchanged. Each has its own README; most also have a REPORT.
These three packages are from earlier sessions, copied here unchanged. Each has its own README and REPORT.

| Folder | Contents | Main result |
|---|---|---|
| `Erdos307_Exact_Brute_Force/` | `exact_search.py`: exact search with Python's standard library. It uses mass pruning (Σ 1/p > 2) and the square test, then rebuilds and checks any survivor with `Fraction`. | 59 primes: complete, 0 solutions. Sizes 60–65 with every prime ≤ 313: complete, 0. |
| `Erdos307_Range_Extension/` | The same engine, run in disjoint pieces (by set size and the two largest primes), plus a GMP cross-check. | Every set size with every prime ≤ 359: complete, 0 solutions. Exactly 60 primes, all ≤ 1000: complete (347,478,579 sets with Σ 1/p > 2), 0. Exactly 61 primes, all ≤ 1000: partial. |
| `Erdos307_Nonexistence_Attempt/` | `PROOF_ATTEMPT.md` and two Lean files: a nonexistence attempt that is explicitly **incomplete**. | Records why uniform contraction and fixed-core descent fail, and the exact gap that is left. |
| `Erdos307_125_Per_Side/` | `PROOF.md`, plus Lean files checking the parity lemma and the finite bounds. | **\|P\| = \|Q\| = 125 is impossible, for primes of every size.** Both sizes are odd, so 2 ∉ P ∪ Q; but 250 odd primes have reciprocal sum ≤ 1.763 < 2. The same argument gives ≥ 1412 primes whenever both sizes are odd (`../notes.md` §4). |
| `Erdos307_Tail_Completion/` | Lean file: fixed cores P₀, Q₀ plus one new prime on each side. | The completion is unique: Dp = a·v + b², Dq = a² + b·u. This sharpens `../notes.md` §4. |
| `Erdos307_125_126_Search/` | GMP "omission" search: list the primes *left out* of a pool slightly larger than 251. | Sizes 125/126 with every prime ≤ 1613: complete (166,586,213 sets with Σ 1/p > 2), 0 solutions. |
| `Erdos307_Huge_Prime_Completions/` | Exact completion r = x/(1 − xy) for sampled 125/125 cores; no limit on the size of r. | 4,001,762 core pairs sampled: 0 give an integer r. A sample only, not exhaustive. |

The exhaustive searches here limit the size of *every* prime. The level-60 search in `../search/` and
`../notes.md` §7 instead allows the largest prime r to be arbitrarily large.

These searches limit the size of *every* prime. The level-60 search in `../search/` and `../notes.md`
§7 instead allows the largest prime r to be arbitrarily large.
